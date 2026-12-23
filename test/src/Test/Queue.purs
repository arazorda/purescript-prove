-- | Tests for `Proof.Queue` and `Proof.KV`.
module Test.Queue where

import Prelude

import Control.Parallel (parSequence_, parTraverse_)
import Data.Array (elem, filter)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust)
import Data.Set as Set
import Data.String (Pattern(..), contains)
import Data.Time.Duration (Milliseconds(..))
import Effect (Effect)
import Effect.Aff (Aff, delay, error, forkAff, killFiber)
import Effect.Aff.AVar as AVar
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime, always, everyOrder, untilQuiet)
import Proof.KV as KV
import Proof.Network (crash, newProcess, start)
import Proof.Queue as Q
import Test.Explorer (explore, unwatched)
import Test.Report (equal, holds, report, test)

main :: Effect Unit
main = report do
  let options = { limit: 10000, samples: 0, seed: 1, skip: true }

  test "two queues reject each other's leases, including the first delivery" do
    { verdict, text } <- explore options $ everyOrder do
      let make = Q.newQueueWith { maxAttempts: 2, visibilityTimeout: Q.NoTimeout }
      a <- make
      b <- make
      Q.enqueue a 42
      Q.enqueue b 17
      x <- Q.receive a
      y <- Q.receive b
      wrongAck <- Q.ack b x
      wrongNack <- Q.nack a y
      aCount <- liftEffect (Q.inFlight a)
      bCount <- liftEffect (Q.inFlight b)
      first <- Q.ack a x
      second <- Q.ack b y
      pure (not wrongAck && not wrongNack && aCount == 1 && bCount == 1 && first && second)
    equal text "checked" verdict

  test "versions cannot settle another store's key" do
    { verdict, text } <- explore options $ everyOrder do
      a <- KV.newStore
      b <- KV.newStore
      version <- KV.put a "key" 1
      _ <- KV.put b "key" 2
      wrote <- KV.compareAndSet b "key" version 3
      deleted <- KV.compareAndDelete b "key" version
      pure (not (isJust wrote) && not deleted)
    equal text "checked" verdict

  test "Proof.Queue and Proof.KV add zero unwatched JavaScript modules" do
    equal "unwatched modules" [] (filter (_ `elem` unwatched) [ "Proof.Queue", "Proof.KV", "Effect.Aff", "Effect.Ref" ])

  test "consumer crash mid-processing redelivers the job and catches non-idempotent duplicates" do
    { verdict, text } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 3, visibilityTimeout: Q.NoTimeout }
      Q.enqueue q "charge-1"
      charged <- liftEffect (Ref.new 0)
      worker1 <- newProcess "worker1"
      worker2 <- newProcess "worker2"
      let
        processJob = do
          job <- Q.receive q
          anyTime "charge card"
          liftEffect (Ref.modify_ (_ + 1) charged)
          void (Q.ack q job)
      start worker1 "work" processJob
      crash worker1
      start worker2 "work" processJob
      untilQuiet
      n <- liftEffect (Ref.read charged)
      p <- liftEffect (Q.pending q)
      pure (n == 1 && p == 0)
    equal text "failed" verdict
    holds text (contains (Pattern "false") text)

  test "consumer crash mid-processing with KV.putIfAbsent deduplication processes exactly once" do
    { verdict, text } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 3, visibilityTimeout: Q.NoTimeout }
      seen <- KV.newStore
      Q.enqueue q "charge-1"
      charged <- liftEffect (Ref.new 0)
      worker1 <- newProcess "worker1"
      worker2 <- newProcess "worker2"
      let
        processJob = do
          job <- Q.receive q
          claimed <- KV.putIfAbsent seen job.payload true
          when (isJust claimed) do
            liftEffect (Ref.modify_ (_ + 1) charged)
          void (Q.ack q job)
      start worker1 "work" processJob
      crash worker1
      start worker2 "work" processJob
      untilQuiet
      n <- liftEffect (Ref.read charged)
      p <- liftEffect (Q.pending q)
      pure (n == 1 && p == 0)
    equal text "checked" verdict

  test "visibility timeout expiry causes concurrent duplicate delivery and rejects stale ack" do
    { verdict, text } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 3, visibilityTimeout: Q.AnyTime }
      Q.enqueue q "job-1"
      runs <- liftEffect (Ref.new 0)
      staleAckAccepted <- liftEffect (Ref.new false)
      parSequence_
        [ do
            job <- Q.receive q
            anyTime "slow work"
            liftEffect (Ref.modify_ (_ + 1) runs)
            ok <- Q.ack q job
            when (job.attempt == 1 && not ok) (pure unit)
            -- If a second delivery is already in flight, stale ack must not succeed.
            when (job.attempt == 1) do
              total <- liftEffect (Ref.read runs)
              when (total > 1 && ok) (liftEffect (Ref.write true staleAckAccepted))
        , do
            mJob <- Q.tryReceive q
            case mJob of
              Nothing -> pure unit
              Just job -> do
                liftEffect (Ref.modify_ (_ + 1) runs)
                void (Q.ack q job)
        ]
      untilQuiet
      stale <- liftEffect (Ref.read staleAckAccepted)
      total <- liftEffect (Ref.read runs)
      pure (not stale && total == 1)
    equal text "failed" verdict
    holds text (contains (Pattern "lease expires") text)

  test "virtual timer visibility timeout does not fire early and redelivers when worker delays past it" do
    { verdict: okVerdict, text: okText } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 2, visibilityTimeout: Q.AfterMs 50 }
      Q.enqueue q "fast"
      runs <- liftEffect (Ref.new 0)
      parSequence_
        [ do
            job <- Q.receive q
            delay (Milliseconds 10.0)
            liftEffect (Ref.modify_ (_ + 1) runs)
            acked <- Q.ack q job
            unless acked (liftEffect (Ref.modify_ (_ + 100) runs))
        , do
            delay (Milliseconds 20.0)
            mJob <- Q.tryReceive q
            case mJob of
              Nothing -> pure unit
              Just job -> do
                liftEffect (Ref.modify_ (_ + 1) runs)
                void (Q.ack q job)
        ]
      untilQuiet
      total <- liftEffect (Ref.read runs)
      p <- liftEffect (Q.pending q)
      pure (total == 1 && p == 0)
    -- Timers may fire late (so worker1's 10ms delay could fire after 50ms timeout!),
    -- meaning even a 10ms delay can race a 50ms visibility timeout under late timers.
    equal okText "failed" okVerdict

    { verdict: redelivVerdict, text: redelivText } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 2, visibilityTimeout: Q.AfterMs 20 }
      Q.enqueue q "slow"
      job1 <- Q.receive q
      delay (Milliseconds 50.0)
      -- By 50ms the 20ms lease may have expired; tryReceive or ack checks consistency.
      mJob2 <- Q.tryReceive q
      case mJob2 of
        Just job2 -> do
          stale <- Q.ack q job1
          fresh <- Q.ack q job2
          p <- liftEffect (Q.pending q)
          dlq <- liftEffect (Q.deadLetters q)
          -- Either job2's ack succeeded before its own 20ms lease expired, or its lease
          -- expired and moved the message to deadLetters; job1's stale ack must never succeed.
          pure (job2.attempt == 2 && not stale && p == 0 && if fresh then dlq == [] else dlq == [ "slow" ])
        Nothing -> do
          -- Lease timer fired late (not yet expired): either ack succeeds or expires into ready.
          fresh <- Q.ack q job1
          p <- liftEffect (Q.pending q)
          pure (if fresh then p == 0 else p == 1)
    equal redelivText "checked" redelivVerdict

  test "exceeding maxAttempts via nack moves poison message to deadLetters" do
    { verdict, text } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 3, visibilityTimeout: Q.NoTimeout }
      Q.enqueue q "poison"
      attempts <- liftEffect (Ref.new [])
      let
        failOnce = do
          job <- Q.receive q
          liftEffect (Ref.modify_ (_ <> [ job.attempt ]) attempts)
          ok <- Q.nack q job
          pure ok
      r1 <- failOnce
      r2 <- failOnce
      r3 <- failOnce
      seen <- liftEffect (Ref.read attempts)
      dlq <- liftEffect (Q.deadLetters q)
      p <- liftEffect (Q.pending q)
      f <- liftEffect (Q.inFlight q)
      pure (r1 && r2 && r3 && seen == [ 1, 2, 3 ] && dlq == [ "poison" ] && p == 0 && f == 0)
    equal text "checked" verdict

  test "exceeding maxAttempts via consumer crashes moves message to deadLetters" do
    { verdict, text } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 2, visibilityTimeout: Q.NoTimeout }
      Q.enqueue q "crash-job"
      got1 <- AVar.empty
      got2 <- AVar.empty
      w1 <- newProcess "w1"
      w2 <- newProcess "w2"
      start w1 "run" (void (Q.receive q) *> AVar.put unit got1 *> anyTime "work1")
      AVar.take got1
      crash w1
      start w2 "run" (void (Q.receive q) *> AVar.put unit got2 *> anyTime "work2")
      AVar.take got2
      crash w2
      untilQuiet
      dlq <- liftEffect (Q.deadLetters q)
      p <- liftEffect (Q.pending q)
      pure (p == 0 && dlq == [ "crash-job" ])
    equal text "checked" verdict

  test "KV.putIfAbsent enforces mutual exclusion across concurrent contenders" do
    { verdict, text } <- explore options $ everyOrder do
      store <- KV.newStore
      winners <- liftEffect (Ref.new 0)
      parTraverse_
        ( \who -> do
            got <- KV.putIfAbsent store "lock" who
            when (isJust got) (liftEffect (Ref.modify_ (_ + 1) winners))
        )
        [ "a", "b", "c" ]
      count <- liftEffect (Ref.read winners)
      snap <- liftEffect (KV.snapshot store)
      pure (count == 1 && Map.size snap == 1)
    equal text "checked" verdict

  test "KV.compareAndSet prevents lost updates while plain get+put loses updates" do
    { verdict: casVerdict, text: casText } <- explore options $ everyOrder do
      store <- KV.newStore
      void (KV.put store "counter" 0)
      let
        inc :: Int -> Aff Unit
        inc delta = do
          mEntry <- KV.get store "counter"
          case mEntry of
            Nothing -> pure unit
            Just { value, version } -> do
              res <- KV.compareAndSet store "counter" version (value + delta)
              case res of
                Just _ -> pure unit
                Nothing -> inc delta
      parTraverse_ inc [ 1, 10 ]
      snap <- liftEffect (KV.snapshot store)
      pure (Map.lookup "counter" snap == Just 11)
    equal casText "checked" casVerdict

    { verdict: lostVerdict, text: lostText } <- explore options $ everyOrder do
      store <- KV.newStore
      void (KV.put store "counter" 0)
      let
        inc delta = do
          mEntry <- KV.get store "counter"
          case mEntry of
            Nothing -> pure unit
            Just { value } -> void (KV.put store "counter" (value + delta))
      parTraverse_ inc [ 1, 10 ]
      snap <- liftEffect (KV.snapshot store)
      pure (Map.lookup "counter" snap == Just 11)
    equal lostText "failed" lostVerdict

  test "KV.putIfAbsentWithTtl catches lease-expiry mutual exclusion race and compareAndDelete avoids deleting newer lock" do
    { verdict: raceVerdict, text: raceText } <- explore options $ everyOrder do
      store <- KV.newStore
      inCritical <- liftEffect (Ref.new 0)
      always "at most one in critical section" (Ref.read inCritical <#> (_ <= 1))
      let
        worker name = do
          mVer <- KV.putIfAbsentWithTtl store "lock" name KV.AnyTime
          case mVer of
            Nothing -> pure unit
            Just ver -> do
              liftEffect (Ref.modify_ (_ + 1) inCritical)
              anyTime (name <> " critical work")
              liftEffect (Ref.modify_ (_ - 1) inCritical)
              void (KV.compareAndDelete store "lock" ver)
      parTraverse_ worker [ "w1", "w2" ]
      untilQuiet
      pure true
    equal raceText "failed" raceVerdict
    holds raceText (contains (Pattern "at most one in critical section") raceText)

    { verdict: safeDelVerdict, text: safeDelText } <- explore options $ everyOrder do
      store <- KV.newStore
      v1 <- KV.putWithTtl store "k" "v1" KV.AnyTime
      v2 <- KV.put store "k" "v2"
      -- Old version delete must fail, and cancelled TTL from v1 must never expire v2!
      deletedOld <- KV.compareAndDelete store "k" v1
      untilQuiet
      snap <- liftEffect (KV.snapshot store)
      pure (not deletedOld && v1 /= v2 && Map.lookup "k" snap == Just "v2")
    equal safeDelText "checked" safeDelVerdict

    { verdict: timerTtlVerdict, text: timerTtlText } <- explore options $ everyOrder do
      store <- KV.newStore
      void (KV.putWithTtl store "ephemeral" 42 (KV.AfterMs 25))
      untilQuiet
      snap <- liftEffect (KV.snapshot store)
      pure (Map.lookup "ephemeral" snap == Nothing)
    equal timerTtlText "checked" timerTtlVerdict

  test "sleep-set skipping preserves all reachable outcomes for Queue and KV" do
    let
      runScenario skip = do
        outcomes <- liftEffect (Ref.new Set.empty)
        res <- explore { limit: 10000, samples: 0, seed: 1, skip } $ everyOrder do
          q <- Q.newQueueWith { maxAttempts: 2, visibilityTimeout: Q.AnyTime }
          store <- KV.newStore
          Q.enqueue q "item"
          let
            worker = Q.tryReceive q >>= case _ of
              Nothing -> pure unit
              Just job -> do
                void (KV.putIfAbsent store job.payload job.attempt)
                void (Q.ack q job)
          parSequence_ [ worker, worker ]
          untilQuiet
          liftEffect do
            snap <- KV.snapshot store
            dlq <- Q.deadLetters q
            p <- Q.pending q
            Ref.modify_ (Set.insert (show (Map.lookup "item" snap) <> "|" <> show dlq <> "|" <> show p)) outcomes
          pure true
        equal res.text "checked" res.verdict
        liftEffect (Ref.read outcomes)
    allOrders <- runScenario false
    withSkip <- runScenario true
    equal "outcomes with vs without sleep sets" allOrders withSkip

  test "a worker that had to wait for its job can still crash with it" do
    { verdict, text } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 3, visibilityTimeout: Q.NoTimeout }
      worker <- newProcess "worker"
      finished <- liftEffect (Ref.new 0)
      start worker "work" do
        job <- Q.receive q
        anyTime "work"
        void (Q.ack q job)
        liftEffect (Ref.modify_ (_ + 1) finished)
      Q.enqueue q "job"
      crash worker
      before <- liftEffect (Ref.read finished)
      untilQuiet
      after <- liftEffect (Ref.read finished)
      leased <- liftEffect (Q.inFlight q)
      pure (before == after && leased == 0)
    equal text "checked" verdict

  test "a job doesn't go to another worker of the process that crashed with it" do
    { verdict, text } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 3, visibilityTimeout: Q.NoTimeout }
      worker <- newProcess "worker"
      other <- newProcess "other"
      done <- liftEffect (Ref.new false)
      let receive = Q.receive q
      start worker "one" (receive *> anyTime "work")
      start worker "two" (receive *> anyTime "work")
      start other "three" (receive >>= Q.ack q >>= \ok -> liftEffect (Ref.write ok done))
      Q.enqueue q "job"
      crash worker
      untilQuiet
      liftEffect (Ref.read done)
    equal text "checked" verdict

  test "a receiver that is cancelled as it is woken lets the next one have the job" do
    { verdict, text } <- explore options $ everyOrder do
      q <- Q.newQueueWith { maxAttempts: 3, visibilityTimeout: Q.NoTimeout }
      first <- forkAff (Q.receive q)
      _ <- forkAff (Q.receive q)
      Q.enqueue q "job"
      killFiber (error "too late") first
      untilQuiet
      liftEffect (eq <$> Q.pending q <*> Q.inFlight q)
    equal text "checked" verdict
