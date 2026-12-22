-- | Regression tests for `Proof.Turso`.
module Test.Turso.Checks where

import Prelude

import Data.Either (Either(..))
import Data.String (Pattern(..), contains)
import Effect (Effect)
import Proof.Concurrent (everyOrder)
import Proof.Turso (Violation(..), batch, newDatabase, table, unique, update)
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
