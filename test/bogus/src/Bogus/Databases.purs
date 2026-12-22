module Bogus.Databases where

import Prelude

import Control.Parallel (parTraverse_, parallel, sequential)
import Data.Array (length, null)
import Data.Either (isRight)
import Data.Foldable (sum)
import Effect.Aff (Aff, attempt)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, everyOrder)
import Proof.Database (Isolation(..), delete, insert, insertIfNew, newDatabase, newDatabaseWith, rows, select, selectForUpdate, selectForUpdateNoWait, table, transaction, unique, update)

type Account = { id :: Int, money :: Int }

-- | Looking first doesn't help if others look at the same time.
bookedTwice :: Isolation -> EveryOrder
bookedTwice isolation = everyOrder do
  db <- newDatabase
  bookings <- table db "bookings" _.guest [] []
  let
    book guest = transaction db isolation \tx -> do
      others <- select tx bookings (\b -> b.seat == 1)
      when (null others) (insert tx bookings { guest, seat: 1 })
  parTraverse_ (attempt <<< book) [ "ann", "bob" ]
  liftEffect (rows bookings <#> \all -> length all == 1)

readCommitted :: EveryOrder
readCommitted = bookedTwice ReadCommitted

repeatableRead :: EveryOrder
repeatableRead = bookedTwice RepeatableRead

-- | It is safe, but only because it fails one of them, which then has to try again.
alwaysCommits :: EveryOrder
alwaysCommits = everyOrder do
  db <- newDatabase
  accounts <- table db "accounts" _.id [] [ { id: 1, money: 0 }, { id: 2, money: 0 } ]
  let
    copy from to = transaction db Serializable \tx -> do
      found <- select tx accounts (\a -> a.id == from)
      void (update tx accounts (\a -> a.id == to) _ { money = 1 + sum (map _.money found) })
  parTraverse_ (\{ from, to } -> copy from to) [ { from: 1, to: 2 }, { from: 2, to: 1 } ]
  pure true

lostUpdate :: EveryOrder
lostUpdate = everyOrder do
  db <- newDatabase
  accounts <- table db "accounts" _.id [] [ { id: 1, money: 0 } ]
  let
    deposit n = transaction db ReadCommitted \tx -> do
      found <- select tx accounts (\a -> a.id == 1)
      void (update tx accounts (\a -> a.id == 1) _ { money = n + sum (map _.money found) })
  parTraverse_ deposit [ 1, 10 ]
  liftEffect (rows accounts <#> \all -> sum (map _.money all) == 11)

-- | They lock the same rows the other way around.
deadlock :: EveryOrder
deadlock = everyOrder do
  db <- newDatabase
  accounts <- table db "accounts" _.id [] [ { id: 1, money: 0 }, { id: 2, money: 0 } ]
  let
    lock tx id = void (selectForUpdate tx accounts (\a -> a.id == id))
    both a b = transaction db ReadCommitted \tx -> lock tx a *> lock tx b :: Aff Unit
  parTraverse_ (\{ a, b } -> both a b) [ { a: 1, b: 2 }, { a: 2, b: 1 } ]
  pure true

-- | After a statement has failed, a transaction can't save anything, and doesn't say so.
goesOn :: EveryOrder
goesOn = everyOrder do
  db <- newDatabase
  users <- table db "users" _.id [ unique _.email ] [ { id: 1, email: "a" } ]
  transaction db ReadCommitted \tx -> do
    _ <- attempt (insert tx users { id: 2, email: "a" })
    void (attempt (insert tx users { id: 3, email: "b" }))
  liftEffect (rows users <#> \all -> length all == 2)

-- | In Postgres, `ON CONFLICT DO NOTHING` does not take an `SIReadLock` on a conflicting row,
-- | so even under `Serializable` both transactions can commit with write skew.
insertIfNewWriteSkew :: EveryOrder
insertIfNewWriteSkew = everyOrder do
  db <- newDatabase
  t <- table db "t" _.id [] [ { id: 1, n: 1 } ]
  sawConflict <- liftEffect (Ref.new false)
  sawEmpty <- liftEffect (Ref.new false)
  let
    t1 = transaction db Serializable \tx -> do
      inserted <- insertIfNew tx t { id: 1, n: 1 }
      insert tx t { id: 2, n: 2 }
      liftEffect (Ref.write (not inserted) sawConflict)
    t2 = transaction db Serializable \tx -> do
      found <- select tx t (\r -> r.id == 2)
      void (delete tx t (\r -> r.id == 1))
      liftEffect (Ref.write (null found) sawEmpty)
  { r1, r2 } <- sequential ({ r1: _, r2: _ } <$> parallel (attempt t1) <*> parallel (attempt t2))
  both <- liftEffect ((&&) <$> Ref.read sawConflict <*> Ref.read sawEmpty)
  pure (not (isRight r1 && isRight r2 && both))

-- | Holding a pooled connection while starting a nested transaction deadlocks the pool.
poolStarvation :: EveryOrder
poolStarvation = everyOrder do
  db <- newDatabaseWith { connections: 1 }
  accounts <- table db "accounts" _.id [] [ { id: 1, money: 0 } ]
  transaction db ReadCommitted \tx -> do
    void (select tx accounts (\a -> a.id == 1))
    transaction db ReadCommitted \inner ->
      void (update inner accounts (\a -> a.id == 1) _ { money = 1 })
  pure true

-- | Claiming a job with plain `select` instead of `selectForUpdateSkipLocked` lets two
-- | workers run the same job twice.
missingSkipLocked :: EveryOrder
missingSkipLocked = everyOrder do
  db <- newDatabase
  jobs <- table db "jobs" _.id [] [ { id: 1, done: false } ]
  runs <- liftEffect (Ref.new 0)
  let
    worker = transaction db ReadCommitted \tx -> do
      found <- select tx jobs (not <<< _.done)
      unless (null found) do
        void (update tx jobs (\j -> j.id == 1) _ { done = true })
        liftEffect (Ref.modify_ (_ + 1) runs)
  parTraverse_ (const worker) [ 1, 2 ]
  liftEffect (Ref.read runs <#> (_ == 1))

-- | `selectForUpdateNoWait` fails immediately if another transaction holds the lock.
unhandledNoWait :: EveryOrder
unhandledNoWait = everyOrder do
  db <- newDatabase
  accounts <- table db "accounts" _.id [] [ { id: 1, money: 0 } ]
  let touch = transaction db ReadCommitted \tx -> void (selectForUpdateNoWait tx accounts (\a -> a.id == 1))
  parTraverse_ (const touch) [ 1, 2 ]
  pure true
