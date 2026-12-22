-- | Prints how each of the cases can end in `Proof.Database`.
module Test.Database.Model where

import Prelude

import Control.Parallel (parTraverse)
import Data.Argonaut.Core (stringify)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (fromFoldable)
import Data.Either (Either(..), either)
import Data.Foldable (fold)
import Data.Set (Set)
import Data.Set as Set
import Data.String (joinWith)
import Data.Traversable (for, traverse)
import Effect (Effect)
import Effect.Aff (Aff, attempt)
import Effect.Class (liftEffect)
import Effect.Exception (message)
import Effect.Ref as Ref
import Proof.Concurrent (everyOrder)
import Proof.Database (Table, Transaction, delete, insert, insertIfNew, newDatabase, rows, savepoint, select, selectForUpdate, selectForUpdateNoWait, selectForUpdateSkipLocked, table, transaction, uniqueNamed, update, upsert, upsertOn)
import Test.Database.Cases (Case, Entry, Statement(..), cases, shown, start)
import Test.Explorer (explore)
import Test.Report (equal, report, say)

main :: Effect Unit
main = report do
  ends <- liftEffect cases >>= traverse endsOf
  say (stringify (encodeJson (map (fromFoldable :: Set String -> Array String) ends)))

endsOf :: Case -> Aff (Set String)
endsOf c = do
  ends <- liftEffect (Ref.new Set.empty)
  { verdict, text } <- explore { limit: 100000, samples: 0, seed: 1, skip: true } $ everyOrder do
    db <- newDatabase
    t <- table db "t" _.id (if c.unique then [ uniqueNamed "n" _.n ] else []) start
    logs <- c.programs # parTraverse \program ->
      either (\e -> "failed: " <> message e) fold <$> attempt (transaction db c.isolation \tx -> for program (map (_ <> ";") <<< run tx t))
    liftEffect do
      left <- rows t
      Ref.modify_ (Set.insert (joinWith " | " logs <> " => " <> shown left)) ends
    pure true
  equal text "checked" verdict
  liftEffect (Ref.read ends)

run :: Transaction -> Table Int Entry -> Statement -> Aff String
run tx t = case _ of
  Select n -> shown <$> select tx t (has n)
  SelectForUpdate n -> shown <$> selectForUpdate tx t (has n)
  SelectForUpdateSkipLocked n -> shown <$> selectForUpdateSkipLocked tx t (has n)
  SelectForUpdateNoWait n -> shown <$> selectForUpdateNoWait tx t (has n)
  Update n new -> show <$> update tx t (has n) _ { n = new.n }
  UpdateById id new -> show <$> update tx t (\row -> row.id == id) _ { n = new.n }
  Delete n -> show <$> delete tx t (has n)
  Insert row -> "1" <$ insert tx t row
  InsertIfNew row -> (if _ then "1" else "0") <$> insertIfNew tx t row
  Upsert row delta -> shown <<< pure <$> upsert tx t row \old -> old { n = ((old.n + delta) `mod` 4) + 1 }
  UpsertOnN row delta -> shown <<< pure <$> upsertOn tx t "n" row \old -> old { n = ((old.n + delta) `mod` 4) + 1 }
  Savepoint body -> savepoint tx (for body (map (_ <> ";") <<< run tx t)) <#> case _ of
    Right logs -> "sp(" <> fold logs <> ")"
    Left e -> "sp-failed(" <> message e <> ")"
  where
  has n row = row.n == n
