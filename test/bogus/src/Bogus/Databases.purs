module Bogus.Databases where

import Prelude

import Control.Parallel (parTraverse_)
import Data.Array (length, null)
import Data.Foldable (sum)
import Effect.Aff (Aff, attempt)
import Effect.Class (liftEffect)
import Proof.Concurrent (EveryOrder, everyOrder)
import Proof.Database (Isolation(..), insert, newDatabase, rows, select, selectForUpdate, table, transaction, unique, update)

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
