module Bogus.Turso where

import Prelude

import Control.Parallel (parTraverse_)
import Data.Array (any, filter, length, null)
import Data.Either (Either(..), isLeft)
import Data.Maybe (isJust)
import Effect.Aff (Aff, attempt)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, everyOrder, untilQuiet)
import Proof.Network (crash, newProcess, start)
import Proof.Turso (Database, Table, batch, check, delete, from, insert, insertIfNewReturning, mayLoseAnswers, newDatabase, onDeleteCascade, rows, select, table, unique, update, updateFrom, upsert, upsertReturning)

type Item = { id :: Int, stock :: Int }
type Order = { id :: Int, waiting :: Boolean }

-- | Doing it twice gives nothing back twice, but only because it never gives anything back: when it
-- | looks for the order, that isn't waiting anymore.
neverComesBack :: EveryOrder
neverComesBack = everyOrder do
  db <- newDatabase
  items <- table db [ unique "items.id" _.id ] [ { id: 1, stock: 0 } ]
  orders <- table db [ unique "orders.id" _.id ] [ { id: 1, waiting: true } ]
  let
    reject = batch db "rejects" ado
      _ <- update orders _.waiting _ { waiting = false }
      _ <- updateFrom (filter _.waiting <$> from orders) items (\waiting _ -> not (null waiting)) (\_ i -> i { stock = i.stock + 1 })
      in unit
  parTraverse_ (const reject) [ 1, 2 ]
  liftEffect (rows items) <#> (_ == [ { id: 1, stock: 1 } ])

-- | Between two batches, others can do something.
looksFirst :: EveryOrder
looksFirst = everyOrder do
  db <- newDatabase
  items <- table db [ unique "items.id" _.id ] [ { id: 1, stock: 1 } ]
  let
    buy = batch db "looks" (select (from items)) >>= case _ of
      Right found | any (\i -> i.stock > 0) found -> void (batch db "buys" (update items (const true) \i -> i { stock = i.stock - 1 }))
      _ -> pure unit
  parTraverse_ (const buy) [ 1, 2 ]
  liftEffect (rows items) <#> (_ == [ { id: 1, stock: 0 } ])

-- | A constraint that fails isn't an error, so it has to be looked at.
alwaysBuys :: EveryOrder
alwaysBuys = everyOrder do
  db <- newDatabase
  items <- table db [ check "in_stock" \i -> i.stock >= 0 ] [ { id: 1, stock: 1 } ]
  sales <- table db [ unique "sales.id" _.id ] []
  parTraverse_ (\id -> batch db "buys" (insert sales { id } *> update items (const true) \i -> i { stock = i.stock - 1 })) [ 1, 2 ]
  liftEffect (rows sales) <#> \all -> length all == 2

-- | Somebody orders over a network that loses things.
ordering :: (Database -> Table Order -> Aff Boolean) -> EveryOrder
ordering program = everyOrder do
  db <- newDatabase
  orders <- table db [ unique "orders.id" _.id ] []
  program (mayLoseAnswers db) orders

order :: Database -> Table Order -> Int -> Aff Boolean
order db orders id = attempt (batch db ("order " <> show id) (insert orders { id, waiting: true })) <#> isLeft

noAnswerMeansNo :: EveryOrder
noAnswerMeansNo = ordering \db orders -> do
  unanswered <- order db orders 1
  untilQuiet
  liftEffect (rows orders) <#> \all -> not unanswered || null all

noAnswerMeansYes :: EveryOrder
noAnswerMeansYes = ordering \db orders -> do
  _ <- order db orders 1
  untilQuiet
  liftEffect (rows orders) <#> \all -> length all == 1

-- | The first one can still come after the second one.
neverLate :: EveryOrder
neverLate = ordering \db orders -> do
  _ <- order db orders 1
  _ <- order db orders 2
  untilQuiet
  liftEffect (rows orders) <#> \all -> map _.id all /= [ 2, 1 ]

crashing :: (Database -> Database) -> ({ told :: Boolean, orders :: Array Order } -> Boolean) -> EveryOrder
crashing over holds = everyOrder do
  db <- newDatabase
  table' <- table db [ unique "orders.id" _.id ] []
  heard <- liftEffect (Ref.new false)
  shop <- newProcess "shop"
  start shop "ordering" (order (over db) table' 1 *> liftEffect (Ref.write true heard))
  crash shop
  untilQuiet
  liftEffect ((\told orders -> holds { told, orders }) <$> Ref.read heard <*> rows table')

crashedBefore :: EveryOrder
crashedBefore = crashing identity (null <<< _.orders)

crashedAfter :: EveryOrder
crashedAfter = crashing identity (not <<< null <<< _.orders)

-- | If the shop never hears anything, it has crashed. What it sent can still arrive.
crashStopsIt :: EveryOrder
crashStopsIt = crashing mayLoseAnswers \{ told, orders } -> told || null orders

crashNeverLosesIt :: EveryOrder
crashNeverLosesIt = crashing mayLoseAnswers \{ told, orders } -> told || not (null orders)

-- | Works in SQLite if the row with 2 goes first.
movesUp :: EveryOrder
movesUp = everyOrder do
  db <- newDatabase
  places <- table db [ unique "places.nth" _.nth ] [ { nth: 1 }, { nth: 2 } ]
  _ <- attempt (batch db "moves" (update places (const true) \p -> p { nth = p.nth + 1 }))
  pure true

-- | Fails with `t.b` if row 1 goes first, and with `t.a` if row 2 goes first.
oldVsNewUniqueOrder :: EveryOrder
oldVsNewUniqueOrder = everyOrder do
  db <- newDatabase
  t <- table db [ unique "t.b" _.b, unique "t.a" _.a ] [ { id: 1, a: 1, b: 1 }, { id: 2, a: 2, b: 2 }, { id: 3, a: 3, b: 9 } ]
  _ <- attempt (batch db "updates" (update t (\r -> r.id /= 3) \r -> if r.id == 1 then r { a = 9, b = 9 } else r { a = 9, b = 2 }))
  pure true

startsBroken :: EveryOrder
startsBroken = everyOrder do
  db <- newDatabase
  _ <- table db [ check "in_stock" \i -> i.stock >= 0 ] [ { id: 1, stock: -1 } ]
  pure true

-- | Deleting a parent with `onDeleteCascade` removes its child rows too.
cascadeRemovesChildren :: EveryOrder
cascadeRemovesChildren = everyOrder do
  db <- newDatabase
  items <- table db [ unique "items.id" _.id ] [ { id: 1, stock: 5 } ]
  orders <- table db [ onDeleteCascade _.item items _.id, unique "orders.id" _.id ] [ { id: 1, item: 1 } ]
  _ <- batch db "remove item" (delete items (\i -> i.id == 1))
  liftEffect (rows orders) <#> \all -> length all == 1

-- | Ignoring the `Either Violation` from an `upsert` that violates a `CHECK` constraint hides a failed write.
upsertViolatesCheck :: EveryOrder
upsertViolatesCheck = everyOrder do
  db <- newDatabase
  items <- table db [ check "in_stock" \i -> i.stock >= 0, unique "items.id" _.id ] [ { id: 1, stock: 0 } ]
  _ <- batch db "decrement" (upsert items "items.id" { id: 1, stock: 0 } \i -> i { stock = i.stock - 1 })
  liftEffect (rows items) <#> (_ == [ { id: 1, stock: -1 } ])

-- | `insertIfNewReturning` returns `Nothing` when a unique conflict skips the insert.
insertIfNewReturningAlwaysJust :: EveryOrder
insertIfNewReturningAlwaysJust = everyOrder do
  db <- newDatabase
  items <- table db [ unique "items.id" _.id ] [ { id: 1, stock: 5 } ]
  res <- batch db "dup" (insertIfNewReturning items { id: 1, stock: 9 })
  pure case res of
    Right row -> isJust row
    Left _ -> false

-- | `upsertReturning` returns the updated row, not the pre-update row.
upsertReturningStale :: EveryOrder
upsertReturningStale = everyOrder do
  db <- newDatabase
  items <- table db [ unique "items.id" _.id ] [ { id: 1, stock: 5 } ]
  res <- batch db "bump" (upsertReturning items "items.id" { id: 1, stock: 1 } \old -> old { stock = old.stock + 2 })
  pure (res == Right { id: 1, stock: 5 })
