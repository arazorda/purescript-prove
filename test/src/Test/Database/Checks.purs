-- | Regression tests for `Proof.Database`.
module Test.Database.Checks where

import Prelude

import Control.Alt ((<|>))
import Control.Parallel (parSequence_, parTraverse_, parallel, sequential)
import Data.Array (all, length, null)
import Data.Either (Either(..), isLeft, isRight)
import Data.Foldable (for_, sum)
import Data.String (Pattern(..), contains)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (attempt, error, forkAff, joinFiber, killFiber, throwError)
import Effect.Aff.AVar as AVar
import Effect.Class (liftEffect)
import Effect.Exception (message)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime, everyOrder, untilQuiet)
import Proof.Database (Isolation(..), delete, insert, insertIfNew, newDatabase, newDatabaseWith, rows, savepoint, select, selectForUpdate, selectForUpdateNoWait, selectForUpdateSkipLocked, table, transaction, unique, uniqueNamed, update, upsert, upsertOn)
import Proof.Network (crash, newProcess, start)
import Test.Explorer (explore)
import Test.Report (equal, holds, report, test)

main :: Effect Unit
main = report do
  let options = { limit: 10000, samples: 0, seed: 1, skip: true }

  test "ownership, transaction lifetime and initial keys" do
    { verdict, text } <- explore options $ everyOrder do
      a <- newDatabase
      b <- newDatabase
      t <- table b "letters" identity [] []
      wrong <- attempt $ transaction a ReadCommitted \tx -> insert tx t 1
      ended <- transaction b ReadCommitted pure
      stale <- attempt (insert ended t 2)
      staleSave <- attempt (savepoint ended (pure unit))
      duplicate <- attempt (table b "letters" identity [] [ 1, 1 ])
      secondary <- attempt (table b "letters" _.id [ unique _.email ] [ { id: 1, email: "a" }, { id: 2, email: "a" } ])
      found <- liftEffect (rows t)
      pure (isLeft wrong && isLeft stale && isLeft staleSave && isLeft duplicate && isLeft secondary && null found)
    equal text "checked" verdict

  test "waiting upsert never restores a finished writer's lock" do
    for_ [ false, true ] \commit -> for_ [ false, true ] \skip -> do
      { verdict, text } <- explore options { limit = 200, skip = skip } $ everyOrder do
        db <- newDatabase
        t <- table db "users" _.id [ uniqueNamed "email" _.email ] []
        let tx = transaction db ReadCommitted
        writer <- forkAff $ attempt $ tx \a -> do
          insert a t { id: 1, email: "b" }
          tx \b -> insert b t { id: 2, email: "a" }
          unless commit (throwError (error "abort original"))
        _ <- attempt $ tx \c -> void $ upsertOn c t "email" { id: 1, email: "a" } identity
        _ <- joinFiber writer
        _ <- tx \d -> void $ insertIfNew d t { id: 1, email: "c" }
        found <- liftEffect (rows t)
        pure (not (null found))
      equal text "checked" verdict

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

  test "selectForUpdateSkipLocked lets concurrent workers claim distinct jobs" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      jobs <- table db "jobs" _.id [] [ { id: 1, done: false }, { id: 2, done: false } ]
      claimed <- liftEffect (Ref.new 0)
      let
        worker1 = transaction db ReadCommitted \tx -> do
          found <- selectForUpdateSkipLocked tx jobs (\j -> j.id == 1 && not j.done)
          for_ found \job -> do
            void (update tx jobs (\j -> j.id == job.id) _ { done = true })
            liftEffect (Ref.modify_ (_ + 1) claimed)
        worker2 = transaction db ReadCommitted \tx -> do
          found <- selectForUpdateSkipLocked tx jobs (not <<< _.done)
          for_ found \job -> do
            void (update tx jobs (\j -> j.id == job.id) _ { done = true })
            liftEffect (Ref.modify_ (_ + 1) claimed)
      parSequence_ [ worker1, worker2 ]
      saved <- liftEffect (rows jobs)
      total <- liftEffect (Ref.read claimed)
      pure (length saved == 2 && all _.done saved && total == 2)
    equal text "checked" verdict

  test "selectForUpdateNoWait fails immediately when another transaction holds the row" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db "t" _.id [] [ { id: 1, n: 1 } ]
      locked <- AVar.empty
      checked <- AVar.empty
      Tuple _ res <- sequential $ Tuple
        <$> parallel (transaction db ReadCommitted \tx -> void (selectForUpdate tx t (\r -> r.id == 1)) *> AVar.put unit locked *> AVar.take checked)
        <*> parallel (AVar.take locked *> attempt (transaction db ReadCommitted \tx -> selectForUpdateNoWait tx t (\r -> r.id == 1)) <* AVar.put unit checked)
      pure case res of
        Left e -> message e == "could not obtain lock on row in relation \"t\""
        Right _ -> false
    equal text "checked" verdict

  test "concurrent ReadCommitted upserts accumulate without lost updates" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      counters <- table db "counters" _.id [ unique _.name ] [ { id: 1, name: "hits", n: 0 } ]
      parTraverse_
        (\delta -> void (transaction db ReadCommitted \tx -> upsert tx counters { id: 1, name: "hits", n: delta } \old -> old { n = old.n + delta }))
        [ 1, 10 ]
      total <- liftEffect (sum <<< map _.n <$> rows counters)
      pure (total == 11)
    equal text "checked" verdict

  test "upsertOn updates on secondary unique constraint" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      users <- table db "users" _.id [ uniqueNamed "email" _.email ] [ { id: 1, email: "a@b", visits: 1 } ]
      res <- transaction db ReadCommitted \tx ->
        upsertOn tx users "email" { id: 99, email: "a@b", visits: 1 } \old -> old { visits = old.visits + 1 }
      saved <- liftEffect (rows users)
      pure (res == { id: 1, email: "a@b", visits: 2 } && saved == [ { id: 1, email: "a@b", visits: 2 } ])
    equal text "checked" verdict

  test "nested savepoints roll back only failed inner changes and keep outer transaction usable" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db "t" _.id [] [ { id: 1, n: 1 } ]
      transaction db ReadCommitted \tx -> do
        insert tx t { id: 2, n: 2 }
        outer <- savepoint tx do
          insert tx t { id: 3, n: 3 }
          inner <- savepoint tx do
            insert tx t { id: 4, n: 4 }
            insert tx t { id: 1, n: 99 }
          pure inner
        case outer of
          Right (Left _) -> insert tx t { id: 5, n: 5 }
          _ -> pure unit
      saved <- liftEffect (rows t)
      pure (length saved == 4 && map _.id saved == [ 1, 2, 3, 5 ])
    equal text "checked" verdict

  test "newDatabaseWith enforces connection pool limit and detects starvation deadlock" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabaseWith { connections: 1 }
      t <- table db "t" _.id [] [ { id: 1, n: 1 } ]
      transaction db ReadCommitted \tx -> do
        _ <- select tx t (const true)
        transaction db ReadCommitted \inner -> void (select inner t (const true))
      pure true
    equal text "failed" verdict
    holds text (contains (Pattern "never ends") text)

  test "newDatabaseWith releases pooled connection when a process crashes" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabaseWith { connections: 1 }
      t <- table db "t" _.id [] [ { id: 1, n: 1 } ]
      worker <- newProcess "worker"
      done <- liftEffect (Ref.new false)
      start worker "work" do
        transaction db ReadCommitted \tx -> do
          void (selectForUpdate tx t (\r -> r.id == 1))
          anyTime "slow work"
      crash worker
      transaction db ReadCommitted \tx -> do
        void (update tx t (\r -> r.id == 1) _ { n = 2 })
        liftEffect (Ref.write true done)
      untilQuiet
      finished <- liftEffect (Ref.read done)
      saved <- liftEffect (rows t)
      pure (finished && saved == [ { id: 1, n: 2 } ])
    equal text "checked" verdict

  test "a transaction that is cancelled as it gets a connection gives it back" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabaseWith { connections: 1 }
      t <- table db "t" _.id [] [ { id: 1, n: 1 } ]
      let look = transaction db ReadCommitted \tx -> length <$> select tx t (const true)
      _ <- sequential (parallel look <|> parallel look)
      eq 1 <$> look
    equal text "checked" verdict

  for_ [ Tuple "a lock" newDatabase, Tuple "a connection" (newDatabaseWith { connections: 1 }) ] \(Tuple what new) ->
    test ("what waits for " <> what <> " stays in its process, and stops when that crashes") do
      { verdict, text } <- explore options $ everyOrder do
        db <- new
        t <- table db "t" _.id [] [ { id: 1, n: 0 } ]
        a <- newProcess "a"
        b <- newProcess "b"
        doneInB <- liftEffect (Ref.new 0)
        let bump = transaction db ReadCommitted \tx -> void (update tx t (const true) \r -> r { n = r.n + 1 })
        start a "one" bump
        start b "two" (bump *> liftEffect (Ref.modify_ (_ + 1) doneInB))
        start b "three" (bump *> liftEffect (Ref.modify_ (_ + 1) doneInB))
        crash b
        before <- liftEffect (Ref.read doneInB)
        untilQuiet
        after <- liftEffect (Ref.read doneInB)
        saved <- liftEffect (sum <<< map _.n <$> rows t)
        pure (before == after && saved >= 1 + after)
      equal text "checked" verdict

  for_ [ Tuple "a transaction" false, Tuple "a savepoint" true ] \(Tuple what inSavepoint) ->
    test ("others can see the locks of " <> what <> " that is about to be rolled back") do
      { verdict, text } <- explore options $ everyOrder do
        db <- newDatabase
        t <- table db "t" _.id [] [ { id: 1, n: 1 } ]
        _ <- forkAff $ attempt $ transaction db ReadCommitted \tx -> do
          let body = selectForUpdate tx t (const true) *> void (throwError (error "in the application"))
          if inSavepoint then void (savepoint tx body) else body
        free <- transaction db ReadCommitted \tx -> selectForUpdateSkipLocked tx t (const true)
        untilQuiet
        pure (length free == 1)
      equal text "failed" verdict
      holds text (contains (Pattern "false") text)

  test "what a savepoint has taken back needs no order with others, as in Postgres" do
    seen <- liftEffect (Ref.new false)
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      x <- table db "x" _.id [] [ { id: 1, n: 0 } ]
      y <- table db "y" _.id [] [ { id: 1, n: 0 } ]
      rolledBack <- AVar.empty
      committed <- AVar.empty
      Tuple one two <- sequential $ Tuple
        <$> parallel
          ( attempt $ transaction db Serializable \tx -> do
              _ <- savepoint tx (update tx x (const true) _ { n = 5 } *> void (throwError (error "in the application")))
              AVar.put unit rolledBack
              AVar.take committed
              void (select tx y (const true))
          )
        <*> parallel
          ( do
              AVar.take rolledBack
              two <- attempt $ transaction db Serializable \tx -> do
                _ <- select tx x (const true)
                void (update tx y (const true) _ { n = 5 })
              AVar.put unit committed
              pure two
          )
      when (isRight one && isRight two) (liftEffect (Ref.write true seen))
      pure true
    equal text "checked" verdict
    equal "both can commit" true =<< liftEffect (Ref.read seen)

  test "what a savepoint has taken back still counts for those that had read it, as in Postgres" do
    seen <- liftEffect (Ref.new false)
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      x <- table db "x" _.id [] [ { id: 1, n: 0 } ]
      y <- table db "y" _.id [] [ { id: 1, n: 0 } ]
      hasRead <- AVar.empty
      rolledBack <- AVar.empty
      Tuple one two <- sequential $ Tuple
        <$> parallel
          ( attempt $ transaction db Serializable \tx -> do
              _ <- select tx y (const true)
              AVar.take hasRead
              _ <- savepoint tx (update tx x (const true) _ { n = 5 } *> void (throwError (error "in the application")))
              AVar.put unit rolledBack
          )
        <*> parallel
          ( attempt $ transaction db Serializable \tx -> do
              _ <- select tx x (const true)
              AVar.put unit hasRead
              AVar.take rolledBack
              void (update tx y (const true) _ { n = 5 })
          )
      when (isRight one && isRight two) (liftEffect (Ref.write true seen))
      pure true
    equal text "checked" verdict
    equal "both can commit" false =<< liftEffect (Ref.read seen)

  test "an upsert can fail if another transaction deletes or changes the row that it has found" do
    let
      overtaken isolation upserts changes = explore options $ everyOrder do
        db <- newDatabase
        t <- table db "t" _.id [ uniqueNamed "n" _.n ] [ { id: 1, n: 1 } ]
        Tuple one two <- sequential $ Tuple
          <$> parallel (attempt (transaction db isolation \tx -> upserts tx t))
          <*> parallel (attempt (transaction db isolation \tx -> changes tx t))
        for_ [ void one, void two ] case _ of
          Left e | message e /= "could not serialize access" -> throwError e
          _ -> pure unit
        pure (isRight one || not (isRight two))
      deleted isolation = overtaken isolation (\tx t -> upsert tx t { id: 1, n: 3 } _ { n = 3 }) (\tx t -> delete tx t (_.id >>> eq 1))
      changed isolation = overtaken isolation (\tx t -> upsertOn tx t "n" { id: 5, n: 1 } _ { n = 3 }) (\tx t -> update tx t (_.id >>> eq 1) _ { n = 2 })
    for_ [ deleted, changed ] \check -> do
      for_ [ RepeatableRead, Serializable ] \isolation -> do
        { verdict, text } <- check isolation
        equal text "failed" verdict
        holds text (contains (Pattern "upsert locks what is in t") text)
      again <- check ReadCommitted
      equal again.text "checked" again.verdict

  test "upsertOn can still fail with the key of another at the same time, and upsert can't" do
    let
      both upserts = explore options $ everyOrder do
        db <- newDatabase
        t <- table db "users" _.id [ uniqueNamed "email" _.email ] []
        let one = attempt (transaction db ReadCommitted \tx -> upserts tx t { id: 1, email: "a@b", visits: 1 } \old -> old { visits = old.visits + 1 })
        Tuple a b <- sequential (Tuple <$> parallel one <*> parallel one)
        saved <- liftEffect (rows t)
        for_ [ a, b ] case _ of
          Left e | message e /= "duplicate key in users" -> throwError e
          _ -> pure unit
        pure (isRight a && isRight b && map _.visits saved == [ 2 ])
    onKey <- both upsert
    equal onKey.text "checked" onKey.verdict
    onEmail <- both \tx t -> upsertOn tx t "email"
    equal onEmail.text "failed" onEmail.verdict
    holds onEmail.text (contains (Pattern "false") onEmail.text)

  test "upsertOn needs something that is unique" do
    { verdict, text } <- explore options $ everyOrder do
      db <- newDatabase
      t <- table db "users" _.id [ unique _.email ] []
      attempt (transaction db ReadCommitted \tx -> upsertOn tx t "email" { id: 1, email: "a@b" } identity) <#> case _ of
        Left e -> message e == "nothing in users is a `uniqueNamed` \"email\""
        Right _ -> false
    equal text "checked" verdict
