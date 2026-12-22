-- | Prints how each of the cases can end in `Proof.Turso`.
module Test.Turso.Model where

import Prelude

import Control.Parallel (parTraverse)
import Data.Argonaut.Core (stringify)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (any, elem, filter, fromFoldable, length)
import Data.Either (either)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String (joinWith)
import Data.Traversable (traverse)
import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (everyOrder)
import Proof.Turso (Batch, Table, Violation(..), batch, check, delete, deleteFrom, from, insert, insertFrom, insertIfNew, insertIfNewFrom, newDatabase, referencesMaybe, rows, select, table, unique, uniqueMaybe, update, updateFrom)
import Test.Explorer (explore)
import Test.Report (equal, report, say)
import Test.Turso.Cases (Case, Item, Line, Statement(..), cases, end, items, lines, startItems, startLines)

main :: Effect Unit
main = report do
  ends <- liftEffect cases >>= traverse endsOf
  say (stringify (encodeJson (map (fromFoldable :: Set String -> Array String) ends)))

endsOf :: Case -> Aff (Set String)
endsOf programs = do
  ends <- liftEffect (Ref.new Set.empty)
  { verdict, text } <- explore { limit: 100000, samples: 0, seed: 1, skip: true } $ everyOrder do
    db <- newDatabase
    i <- table db
      [ check "low" \r -> r.n >= 1
      , check "nonzero" \r -> r.n /= 0
      , check "high" \r -> r.n <= 4
      , uniqueMaybe "items.u" _.u
      , uniqueMaybe "items.v" _.v
      , unique "items.id" _.id
      ]
      startItems
    l <- table db [ referencesMaybe _.item i _.id, unique "lines.id" _.id ] startLines
    logs <- programs # parTraverse \batches -> batches # traverse \statements ->
      either failure (joinWith ",") <$> batch db "batch" (traverse (run i l) statements)
    liftEffect do
      left <- (\a b -> [ items a, lines b ]) <$> rows i <*> rows l
      Ref.modify_ (Set.insert (end logs left)) ends
    pure true
  equal (show programs <> "\n" <> text) "checked" verdict
  liftEffect (Ref.read ends)
  where
  failure = case _ of
    Check name -> "CHECK constraint failed: " <> name
    Unique name -> "UNIQUE constraint failed: " <> name
    ForeignKey -> "FOREIGN KEY constraint failed"

run :: Table Item -> Table Line -> Statement -> Batch String
run i l = case _ of
  Items -> items <$> select (from i)
  Lines -> lines <$> select (from l)
  InsertItem row -> show <$> insert i row
  InsertItemIfNew row -> show <$> insertIfNew i row
  InsertLine row -> show <$> insert l row
  InsertLineIfNew row -> show <$> insertIfNew l row
  InsertLines n -> show <$> insertFrom l (linesFor n)
  InsertLinesIfNew n -> show <$> insertIfNewFrom l (linesFor n)
  Add { from: n, more } -> show <$> update i (\r -> r.n >= n) \r -> r { n = r.n + more }
  SetU id u -> show <$> update i (\r -> r.id == id) _ { u = u }
  SetBoth id new -> show <$> update i (\r -> r.id == id) _ { u = Just new, v = Just new }
  SetItem id item -> show <$> update l (\r -> r.id == id) _ { item = item }
  AddLines -> show <$> updateFrom (from l) i (\all r -> any (isOf r) all) \all r -> r { n = r.n + length (filter (isOf r) all) }
  DeleteItem id -> show <$> delete i (\r -> r.id == id)
  DeleteLines n -> show <$> delete l (\r -> r.n == n)
  DeleteLinesOf n -> show <$> deleteFrom (withN n) l \ids r -> elem r.item (map Just ids)
  where
  isOf item line = line.item == Just item.id
  withN n = map _.id <<< filter (\r -> r.n == n) <$> from i
  linesFor n = map (\id -> { id, item: Just id, n }) <$> withN n
