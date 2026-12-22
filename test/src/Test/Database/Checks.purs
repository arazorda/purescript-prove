-- | Regression tests for `Proof.Database`.
module Test.Database.Checks where

import Prelude

import Control.Parallel (parSequence_, parallel, sequential)
import Data.Array (null)
import Data.Either (Either(..), isRight)
import Data.String (Pattern(..), contains)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (attempt, error, forkAff, joinFiber, killFiber)
import Effect.Aff.AVar as AVar
import Effect.Class (liftEffect)
import Effect.Exception (message)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime, everyOrder)
import Proof.Database (Isolation(..), delete, insert, insertIfNew, newDatabase, select, selectForUpdate, table, transaction)
import Test.Explorer (explore)
import Test.Report (equal, holds, report, test)

main :: Effect Unit
main = report do
  let options = { limit: 10000, samples: 0, seed: 1, skip: true }

  test "a read-only serializable transaction does not make later ones fail" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db "t" _.id [] [ { id: 1, n: 1 }, { id: 2, n: 2 } ]
      transaction db Serializable \tx -> void (select tx t (\r -> r.n == 1))
      parSequence_
        [ transaction db Serializable \tx -> do
            void (select tx t (\r -> r.n == 2))
            insert tx t { id: 3, n: 1 }
        , transaction db Serializable \tx ->
            insert tx t { id: 4, n: 2 }
        ]
      pure true
    equal text "checked" verdict

  test "a concurrent read-only transaction still triggers a serialization failure" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db "t" _.id [] [ { id: 1, n: 1 }, { id: 2, n: 2 } ]
      t2Started <- AVar.empty
      t3Done <- AVar.empty
      t1Done <- AVar.empty
      let
        t2 = attempt $ transaction db Serializable \tx -> do
          void (select tx t (\r -> r.n == 2))
          insert tx t { id: 3, n: 1 }
          AVar.put unit t2Started
          AVar.take t1Done
        t3 = transaction db Serializable \tx -> do
          AVar.take t2Started
          insert tx t { id: 4, n: 2 }
        t1 = transaction db Serializable \tx -> do
          AVar.take t3Done
          void (select tx t (\r -> r.n == 2))
          void (select tx t (\r -> r.n == 1))
      Tuple r2 _ <- sequential $ Tuple
        <$> parallel t2
        <*> parallel (sequential (Tuple <$> parallel (t3 *> AVar.put unit t3Done) <*> parallel (t1 *> AVar.put unit t1Done)))
      pure case r2 of
        Left e -> message e == "could not serialize access"
        Right _ -> false
    equal text "checked" verdict

  test "serializable select + delete write-skew cannot commit both" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db "t" _.id [] [ { id: 1, n: 1 } ]
      saw1 <- liftEffect (Ref.new false)
      sawEmpty <- liftEffect (Ref.new false)
      let
        t1 = transaction db Serializable \tx -> do
          found <- select tx t (\r -> r.id == 1)
          insert tx t { id: 2, n: 2 }
          liftEffect (Ref.write (not (null found)) saw1)
        t2 = transaction db Serializable \tx -> do
          found <- select tx t (\r -> r.id == 2)
          void (delete tx t (\r -> r.id == 1))
          liftEffect (Ref.write (null found) sawEmpty)
      Tuple r1 r2 <- sequential (Tuple <$> parallel (attempt t1) <*> parallel (attempt t2))
      both <- liftEffect ((&&) <$> Ref.read saw1 <*> Ref.read sawEmpty)
      pure (not (isRight r1 && isRight r2 && both))
    equal text "checked" verdict

  test "serializable insertIfNew + delete write-skew matches Postgres by allowing both to commit" do
    { verdict, text } <- explore options $ everyOrder do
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
      Tuple r1 r2 <- sequential (Tuple <$> parallel (attempt t1) <*> parallel (attempt t2))
      both <- liftEffect ((&&) <$> Ref.read sawConflict <*> Ref.read sawEmpty)
      pure (not (isRight r1 && isRight r2 && both))
    equal text "failed" verdict
    holds text (contains (Pattern "false") text)

  test "canceling a waiting statement cleans up db.waiting and avoids false deadlocks" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db "t" _.id [] [ { id: 1, n: 1 }, { id: 2, n: 2 } ]
      locked1 <- AVar.empty
      locked2 <- AVar.empty
      canceled <- AVar.empty
      parSequence_
        [ transaction db ReadCommitted \tx -> do
            void (selectForUpdate tx t (\r -> r.id == 1))
            AVar.put unit locked1
            AVar.take locked2
            waiter <- forkAff (void (selectForUpdate tx t (\r -> r.id == 2)))
            anyTime "give up waiting"
            killFiber (error "cancelled") waiter
            AVar.put unit canceled
        , transaction db ReadCommitted \tx -> do
            AVar.take locked1
            void (selectForUpdate tx t (\r -> r.id == 2))
            AVar.put unit locked2
            AVar.take canceled
            void (selectForUpdate tx t (\r -> r.id == 1))
        ]
      pure true
    equal text "checked" verdict

  test "canceling a transaction blocked in waitFor releases its locks without hanging" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db "t" _.id [] [ { id: 1, n: 1 }, { id: 2, n: 2 } ]
      locked1 <- AVar.empty
      locked2 <- AVar.empty
      f1 <- forkAff $ transaction db ReadCommitted \tx -> do
        void (selectForUpdate tx t (\r -> r.id == 1))
        AVar.put unit locked1
        AVar.take locked2
        void (selectForUpdate tx t (\r -> r.id == 2))
      transaction db ReadCommitted \tx -> do
        void (selectForUpdate tx t (\r -> r.id == 2))
        AVar.put unit locked2
        AVar.take locked1
        anyTime "cancel waiting transaction"
        killFiber (error "cancelled") f1
        void (selectForUpdate tx t (\r -> r.id == 1))
      res <- attempt (joinFiber f1)
      pure case res of
        Left e -> message e == "cancelled"
        Right _ -> false
    equal text "checked" verdict
