-- | Regression tests for `Proof.Turso`.
module Test.Turso.Checks where

import Prelude

import Data.Array (elem, filter, length)
import Data.Either (Either(..), isRight)
import Data.Maybe (Maybe(..), isJust)
import Data.String (Pattern(..), contains)
import Effect (Effect)
import Effect.Class (liftEffect)
import Proof.Concurrent (everyOrder)
import Proof.Turso (Violation(..), batch, check, delete, deleteFromReturning, deleteReturning, from, insert, insertFromReturning, insertIfNewFromReturning, insertIfNewReturning, insertReturning, newDatabase, onDeleteCascade, onDeleteSetNull, references, rows, table, unique, update, updateFromReturning, updateReturning, upsert, upsertFrom, upsertFromReturning, upsertReturning)
import Test.Explorer (explore)
import Test.Report (equal, holds, report, test)

main :: Effect Unit
main = report do
  let
    options = { limit: 1000, samples: 0, seed: 1, skip: true }
    orderError = "it depends on which row this update changes first, and SQLite doesn't promise an order"

  test "multi-row update flags old-vs-new unique conflict order dependence" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db [ unique "t.b" _.b, unique "t.a" _.a ]
        [ { id: 1, a: 1, b: 1 }
        , { id: 2, a: 2, b: 2 }
        , { id: 3, a: 3, b: 9 }
        ]
      _ <- batch db "updates" (update t (\r -> r.id /= 3) \r -> if r.id == 1 then r { a = 9, b = 9 } else r { a = 9, b = 2 })
      pure true
    equal text "failed" verdict
    holds text (contains (Pattern orderError) text)

  test "multi-row update flags intermediate unique conflict order dependence" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db [ unique "t.b" _.b, unique "t.a" _.a ]
        [ { id: 1, a: 1, b: 1 }
        , { id: 2, a: 2, b: 2 }
        , { id: 3, a: 3, b: 3 }
        , { id: 4, a: 4, b: 4 }
        ]
      _ <- batch db "updates" $ update t (const true) \r -> case r.id of
        1 -> r { a = 10, b = 20 }
        2 -> r { a = 10, b = 2 }
        3 -> r { a = 30, b = 20 }
        _ -> r { a = 30, b = 4 }
      pure true
    equal text "failed" verdict
    holds text (contains (Pattern orderError) text)

  test "multi-row update returns the unique violation when every order fails the same way" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db [ unique "t.b" _.b, unique "t.a" _.a ]
        [ { id: 1, a: 1, b: 1 }
        , { id: 2, a: 2, b: 2 }
        , { id: 3, a: 3, b: 9 }
        ]
      res <- batch db "updates" (update t (\r -> r.id /= 3) \r -> r { a = 9, b = 9 })
      pure (res == Left (Unique "t.b"))
    equal text "checked" verdict

  test "multi-row update returns the unique violation when two rows clash only with each other" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db [ unique "t.b" _.b, unique "t.a" _.a ]
        [ { id: 1, a: 1, b: 1 }
        , { id: 2, a: 2, b: 2 }
        ]
      res <- batch db "updates" (update t (const true) \r -> r { a = 9 })
      pure (res == Left (Unique "t.a"))
    equal text "checked" verdict

  test "upsert checks CHECK constraints before conflict resolution and handles multi-row self-conflicts" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db [ check "pos" (\r -> r.n >= 1), unique "t.id" _.id ] [ { id: 1, n: 1 } ]
      r1 <- batch db "bad check" (upsert t "t.id" { id: 1, n: 0 } \old -> old { n = old.n + 1 })
      r2 <- batch db "self conflict" (upsertFrom t "t.id" (pure [ { id: 2, n: 3 }, { id: 2, n: 4 } ]) \old excluded -> old { n = old.n + excluded.n })
      saved <- liftEffect (rows t)
      pure (r1 == Left (Check "pos") && r2 == Right 2 && saved == [ { id: 1, n: 1 }, { id: 2, n: 7 } ])
    equal text "checked" verdict

  test "insertReturning, updateReturning, and deleteReturning return affected rows" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db [ unique "t.id" _.id ] [ { id: 1, n: 10 } ]
      res <- batch db "crud" ado
        ins <- insertReturning t { id: 2, n: 20 }
        upd <- updateReturning t (\r -> r.id == 2) \r -> r { n = r.n + 5 }
        del <- deleteReturning t (\r -> r.id == 1)
        in { ins, upd, del }
      saved <- liftEffect (rows t)
      pure (res == Right { ins: { id: 2, n: 20 }, upd: [ { id: 2, n: 25 } ], del: [ { id: 1, n: 10 } ] } && saved == [ { id: 2, n: 25 } ])
    equal text "checked" verdict

  test "insertIfNewReturning and upsertReturning return only affected rows" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db [ check "pos" (\r -> r.n >= 1), unique "t.id" _.id ] [ { id: 1, n: 10 } ]
      res <- batch db "returning" ado
        skipped <- insertIfNewReturning t { id: 1, n: 99 }
        added <- insertIfNewReturning t { id: 2, n: 20 }
        batchAdd <- insertIfNewFromReturning t (pure [ { id: 2, n: 1 }, { id: 3, n: 30 } ])
        upNew <- upsertReturning t "t.id" { id: 4, n: 40 } \old -> old { n = old.n + 1 }
        upOld <- upsertReturning t "t.id" { id: 1, n: 5 } \old -> old { n = old.n + 5 }
        upSelf <- upsertFromReturning t "t.id" (pure [ { id: 5, n: 2 }, { id: 5, n: 3 } ]) \old ex -> old { n = old.n + ex.n }
        in { skipped, added, batchAdd, upNew, upOld, upSelf }
      saved <- liftEffect (rows t)
      pure
        ( res == Right
            { skipped: Nothing
            , added: Just { id: 2, n: 20 }
            , batchAdd: [ { id: 3, n: 30 } ]
            , upNew: { id: 4, n: 40 }
            , upOld: { id: 1, n: 15 }
            , upSelf: [ { id: 5, n: 2 }, { id: 5, n: 5 } ]
            }
            && saved == [ { id: 1, n: 15 }, { id: 2, n: 20 }, { id: 3, n: 30 }, { id: 4, n: 40 }, { id: 5, n: 5 } ]
        )
    equal text "checked" verdict

  test "multi-level onDeleteCascade and onDeleteSetNull roll back atomically on failure" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      parents <- table db [ unique "p.id" _.id ] [ { id: 1 }, { id: 2 } ]
      children <- table db [ onDeleteCascade _.pid parents _.id, unique "c.id" _.id ] [ { id: 10, pid: 1 }, { id: 20, pid: 2 } ]
      grand <- table db [ references _.cid children _.id, unique "g.id" _.id ] [ { id: 100, cid: 10 } ]
      notes <- table db [ check "has_pid" (isJust <<< _.pid), onDeleteSetNull _.pid _ { pid = Nothing } parents _.id, unique "n.id" _.id ] [ { id: 1, pid: Just 2 } ]
      -- Deleting parent 1 cascades to child 10, which fails Restrict FK from grandchild 100 -> rolls back!
      r1 <- batch db "del1" (delete parents (\p -> p.id == 1))
      -- Deleting parent 2 triggers SetNull on notes, which violates CHECK has_pid -> rolls back!
      r2 <- batch db "del2" (delete parents (\p -> p.id == 2))
      -- Removing grandchild 100 allows parent 1 + child 10 cascade to succeed!
      r3 <- batch db "del1-ok" (delete grand (\g -> g.id == 100) *> delete parents (\p -> p.id == 1))
      ps <- liftEffect (rows parents)
      cs <- liftEffect (rows children)
      ns <- liftEffect (rows notes)
      pure (r1 == Left ForeignKey && r2 == Left (Check "has_pid") && r3 == Right 1 && ps == [ { id: 2 } ] && cs == [ { id: 20, pid: 2 } ] && ns == [ { id: 1, pid: Just 2 } ])
    equal text "checked" verdict

  test "onDeleteCascade rolls back when a later statement in the same batch fails" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      parents <- table db [ unique "p.id" _.id ] [ { id: 1 } ]
      children <- table db [ onDeleteCascade _.pid parents _.id, unique "c.id" _.id ] [ { id: 10, pid: 1 } ]
      res <- batch db "del-then-fail" (delete parents (\p -> p.id == 1) *> insert parents { id: 1 } *> insert parents { id: 1 })
      cs <- liftEffect (rows children)
      pure (res == Left (Unique "p.id") && cs == [ { id: 10, pid: 1 } ])
    equal text "checked" verdict

  test "insertFromReturning, updateFromReturning, and deleteFromReturning return affected rows with subqueries" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      runs <- table db [ check "non_neg" (\r -> r.created >= 0 && r.skipped >= 0), unique "runs.id" _.id ]
        [ { id: 1, created: 0, skipped: 0 } ]
      products <- table db [ unique "products.id" _.id ]
        [ { id: 10, runId: 1 } ]
      res <- batch db "commit-chunk" ado
        inserted <- insertFromReturning products (pure [ { id: 11, runId: 1 }, { id: 12, runId: 1 } ])
        updated <- updateFromReturning
          (length <<< filter (\p -> elem p.id [ 11, 12, 99 ]) <$> from products)
          runs
          (\_ r -> r.id == 1)
          (\created r -> r { created = r.created + created, skipped = r.skipped + (3 - created) })
        emptyUpdate <- updateFromReturning
          (from products)
          runs
          (\_ r -> r.id == 999)
          (\_ r -> r)
        deleted <- deleteFromReturning
          (map _.id <<< filter (\r -> r.created == 2) <$> from runs)
          products
          (\ids p -> elem p.runId ids && p.id == 10)
        in { inserted, updated, emptyUpdate, deleted }
      savedRuns <- liftEffect (rows runs)
      savedProducts <- liftEffect (rows products)
      pure
        ( res == Right
            { inserted: [ { id: 11, runId: 1 }, { id: 12, runId: 1 } ]
            , updated: [ { id: 1, created: 2, skipped: 1 } ]
            , emptyUpdate: []
            , deleted: [ { id: 10, runId: 1 } ]
            }
            && savedRuns == [ { id: 1, created: 2, skipped: 1 } ]
            && savedProducts == [ { id: 11, runId: 1 }, { id: 12, runId: 1 } ]
        )
    equal text "checked" verdict

  test "delete actions start with the last one that was declared, as in SQLite" do
    let
      deleted constraints = explore options $ everyOrder do
        db <- newDatabase
        parents <- table db [ unique "p.id" _.id ] [ { id: 1 } ]
        _ <- table db ([ check "has_y" (isJust <<< _.y) ] <> constraints parents) [ { x: 1, y: Just 1 } ]
        isRight <$> batch db "delete" (delete parents (const true))
      cascade parents = onDeleteCascade _.x parents _.id
      setNull parents = onDeleteSetNull _.y _ { y = Nothing } parents _.id
    first <- deleted \p -> [ setNull p, cascade p ]
    equal first.text "checked" first.verdict
    second <- deleted \p -> [ cascade p, setNull p ]
    equal second.text "failed" second.verdict
