-- | Prints how each of the cases can end in `Proof.Turso`.
module Test.Turso.Model where

import Prelude

import Control.Parallel (parTraverse)
import Data.Argonaut.Core (stringify)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (any, elem, filter, fromFoldable, length)
import Data.Either (either)
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (joinWith)
import Data.Traversable (traverse)
import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (everyOrder)
import Proof.Turso (Batch, Table, Violation(..), batch, check, delete, deleteFrom, deleteFromReturning, deleteReturning, from, insert, insertFrom, insertFromReturning, insertIfNew, insertIfNewFrom, insertIfNewFromReturning, insertIfNewReturning, insertReturning, newDatabase, onDeleteCascade, onDeleteSetNull, referencesMaybe, rows, select, table, unique, uniqueMaybe, update, updateFrom, updateFromReturning, updateReturning, upsert, upsertFrom, upsertFromReturning, upsertReturning)
import Test.Explorer (explore)
import Test.Report (equal, report, say)
import Test.Turso.Cases (Case, Item, Line, Note, Statement(..), Tag, cases, end, items, lines, notes, startItems, startLines, startNotes, startTags, tags)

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
    tg <- table db [ onDeleteCascade _.item i _.id, unique "tags.id" _.id ] startTags
    nt <- table db [ onDeleteSetNull _.item _ { item = Nothing } i _.id, unique "notes.id" _.id ] startNotes
    logs <- programs # parTraverse \batches -> batches # traverse \statements ->
      either failure (joinWith ",") <$> batch db "batch" (traverse (run i l tg nt) statements)
    liftEffect do
      left <- (\a b c d -> [ items a, lines b, tags c, notes d ]) <$> rows i <*> rows l <*> rows tg <*> rows nt
      Ref.modify_ (Set.insert (end logs left)) ends
    pure true
  equal (show programs <> "\n" <> text) "checked" verdict
  liftEffect (Ref.read ends)
  where
  failure = case _ of
    Check name -> "CHECK constraint failed: " <> name
    Unique name -> "UNIQUE constraint failed: " <> name
    ForeignKey -> "FOREIGN KEY constraint failed"

run :: Table Item -> Table Line -> Table Tag -> Table Note -> Statement -> Batch String
run i l tg nt = case _ of
  Items -> items <$> select (from i)
  Lines -> lines <$> select (from l)
  Tags -> tags <$> select (from tg)
  Notes -> notes <$> select (from nt)
  InsertItem row -> show <$> insert i row
  InsertItemReturning row -> items <<< pure <$> insertReturning i row
  InsertItemIfNew row -> show <$> insertIfNew i row
  InsertItemIfNewReturning row -> items <<< maybe [] pure <$> insertIfNewReturning i row
  UpsertItem row delta -> show <$> upsert i "items.id" row \old -> old { n = old.n + delta }
  UpsertItemReturning row delta -> items <<< pure <$> upsertReturning i "items.id" row \old -> old { n = old.n + delta }
  UpsertItemByU row -> show <$> upsert i "items.u" row \old -> old { n = row.n, v = row.v }
  InsertLine row -> show <$> insert l row
  InsertLineIfNew row -> show <$> insertIfNew l row
  InsertTag row -> show <$> insert tg row
  InsertNote row -> show <$> insert nt row
  InsertLines n -> show <$> insertFrom l (linesFor n)
  InsertLinesReturning n -> lines <$> insertFromReturning l (linesFor n)
  InsertLinesIfNew n -> show <$> insertIfNewFrom l (linesFor n)
  InsertLinesIfNewReturning n -> lines <$> insertIfNewFromReturning l (linesFor n)
  UpsertLines n -> show <$> upsertFrom l "lines.id" (linesFor n) \old excluded -> old { item = excluded.item, n = old.n + excluded.n }
  UpsertLinesReturning n -> lines <$> upsertFromReturning l "lines.id" (linesFor n) \old excluded -> old { item = excluded.item, n = old.n + excluded.n }
  Add { from: n, more } -> show <$> update i (\r -> r.n >= n) \r -> r { n = r.n + more }
  SetU id u -> show <$> update i (\r -> r.id == id) _ { u = u }
  SetBoth id new -> show <$> update i (\r -> r.id == id) _ { u = Just new, v = Just new }
  SetItem id item -> show <$> update l (\r -> r.id == id) _ { item = item }
  BumpItemReturning id more -> items <$> updateReturning i (\r -> r.id == id) \r -> r { n = r.n + more }
  AddLines -> show <$> updateFrom (from l) i (\all r -> any (isOf r) all) \all r -> r { n = r.n + length (filter (isOf r) all) }
  AddLinesReturning -> items <$> updateFromReturning (from l) i (\all r -> any (isOf r) all) \all r -> r { n = r.n + length (filter (isOf r) all) }
  DeleteItem id -> show <$> delete i (\r -> r.id == id)
  DeleteItemReturning id -> items <$> deleteReturning i (\r -> r.id == id)
  DeleteLines n -> show <$> delete l (\r -> r.n == n)
  DeleteLinesOf n -> show <$> deleteFrom (withN n) l \ids r -> elem r.item (map Just ids)
  DeleteLinesOfReturning n -> lines <$> deleteFromReturning (withN n) l \ids r -> elem r.item (map Just ids)
  where
  isOf item line = line.item == Just item.id
  withN n = map _.id <<< filter (\r -> r.n == n) <$> from i
  linesFor n = map (\id -> { id, item: Just id, n }) <$> withN n
