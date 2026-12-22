-- | Compares the orders that are tried with those that happen when random programs of
-- | timers and steps run on simulated machines that pause at random moments.
module Test.Orders where

import Prelude

import Data.Array (filter, foldM, head, index, length, mapWithIndex, null, sortWith, snoc, (..), (:))
import Data.DateTime.Instant (unInstant)
import Data.Either (isLeft, isRight)
import Data.Foldable (for_, minimum, sum)
import Data.Int (toNumber)
import Data.JSDate as JSDate
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (Pattern(..), contains)
import Data.Time.Duration (Milliseconds(..))
import Data.Traversable (for)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, attempt, error, forkAff, joinFiber, killFiber)
import Effect.Class (liftEffect)
import Effect.Now (now)
import Effect.Random as Random
import Effect.Ref as Ref
import Effect.Timer (clearInterval, setInterval, setTimeout)
import Proof.Concurrent (EveryOrder(..), choose, everyOrder, untilQuiet)
import Proof.Concurrent as Concurrent
import Proof.Network (crash, later, newProcess, outside, partition, request, requestUnreliably, start)
import Test.Explorer (anyTime, explore, setImmediate)
import Test.Random (Random, below, chance, newRandom, oneOf)
import Test.Report (equal, holds, report, test)

data When = AnyTime | Immediate | After Int

derive instance Eq When
derive instance Ord When

instance Show When where
  show = case _ of
    AnyTime -> "any time"
    Immediate -> "immediately"
    After ms -> "after " <> show ms

-- | Each event is started by an earlier one, or by the program itself, which is -1.
type Program = Array { when :: When, startedBy :: Int }

main :: Effect Unit
main = report do
  random <- liftEffect (newRandom 1)
  test "every order that can happen is tried once, and random runs see most of them" do
    counts <- for (1 .. 150) \_ -> do
      program <- liftEffect (newProgram random)
      { orders, verdict, text } <- tried program { limit: 1000000, samples: 0, seed: 1, skip: false }
      equal (show program) { verdict: "checked", text: show (Set.size orders) <> if Set.size orders == 1 then " order" else " orders" } { verdict, text }
      seed <- liftEffect (below random 1000)
      sampled <- tried program { limit: 1, samples: 200, seed: 1 + seed, skip: false }
      seen <- liftEffect $ Ref.new sampled.orders
      liftEffect $ for_ (1 .. 2000) \_ -> for_ [ plain, node ] \machine -> do
        order <- simulated random machine program
        Ref.modify_ (Set.insert order) seen
      missed <- liftEffect (flip Set.difference orders <$> Ref.read seen)
      equal (show program) Set.empty missed
      pure { all: Set.size orders, sampled: Set.size sampled.orders }
    let
      every = sum (map _.all counts)
      sampled = sum (map _.sampled counts)
    holds ("random runs only saw " <> show sampled <> " of " <> show every <> " orders") (sampled * 10 > every * 9)

  ends "what is cancelled doesn't happen" "1 order" \end -> do
    cancel <- anyTime "a" (end false)
    _ <- anyTime "b" (end true)
    cancel
  ends "an interval repeats until it is cleared" "1 order" \end -> do
    times <- Ref.new 0
    interval <- Ref.new Nothing
    id <- setInterval 10 do
      n <- Ref.modify (_ + 1) times
      when (n == 3) do
        Ref.read interval >>= flip for_ clearInterval
        void (setTimeout 100 (Ref.read times >>= end <<< (_ == 3)))
    Ref.write (Just id) interval
  ends "two intervals of the same period both fire" "1 order" \end -> do
    first <- Ref.new 0
    second <- Ref.new 0
    id1 <- Ref.new Nothing
    id2 <- Ref.new Nothing
    let
      finish = do
        a <- Ref.read first
        b <- Ref.read second
        when (a >= 2 && b >= 2) do
          Ref.read id1 >>= flip for_ clearInterval
          Ref.read id2 >>= flip for_ clearInterval
          end (a == 2 && b == 2)
    i1 <- setInterval 10 (Ref.modify_ (_ + 1) first *> finish)
    i2 <- setInterval 10 (Ref.modify_ (_ + 1) second *> finish)
    Ref.write (Just i1) id1
    Ref.write (Just i2) id2
  ends "timers never fire early by the clock, which is also in new dates" "1 order" \end -> do
    started <- time
    void $ setTimeout 10 $ void $ setTimeout 20 do
      ended <- time
      end (ended.now - started.now >= 30.0 && ended.date == ended.now)
  ends "random numbers are the same in each run" "3 orders" \end -> do
    n <- Random.random
    _ <- anyTime ("a " <> show n) (void (anyTime "c" (pure unit)))
    void (anyTime "b" (end true))
  test "choose with no options fails cleanly" do
    reached <- liftEffect (Ref.new false)
    result <- explore { limit: 1000, samples: 0, seed: 1, skip: false } $ everyOrder do
      _ <- choose "nothing" ([] :: Array Int)
      liftEffect (Ref.write true reached)
      pure true
    equal "verdict" "failed" result.verdict
    holds ("unexpected message: " <> result.text) (contains (Pattern "nothing") result.text && not (contains (Pattern "undefined") result.text))
    equal "never returns" false =<< liftEffect (Ref.read reached)
  test "cancelling untilQuiet removes its pending event" do
    result <- explore { limit: 1000, samples: 0, seed: 1, skip: false } $ everyOrder do
      fiber <- forkAff untilQuiet
      Concurrent.anyTime "cancel"
      killFiber (error "stop") fiber
      untilQuiet
      pure true
    equal "cancelling untilQuiet" { verdict: "checked", text: "1 order" } result
  test "a request gets no ghost answer after timing out" do
    result <- explore { limit: 1000, samples: 0, seed: 1, skip: false } $ everyOrder do
      server <- newProcess "server"
      handled <- liftEffect (Ref.new false)
      outcome <- attempt (request server "ping" (liftEffect (Ref.write true handled)))
      ranBeforeTimeout <- liftEffect (Ref.read handled)
      untilQuiet
      pure (not (isLeft outcome && ranBeforeTimeout))
    equal "verdict" "failed" result.verdict
    holds ("ghost answer fired:\n" <> result.text) (not (contains (Pattern "gets an answer") result.text))
  test "cancelling a request removes its pending answer" do
    result <- explore { limit: 1000, samples: 0, seed: 1, skip: false } $ everyOrder do
      server <- newProcess "server"
      handled <- liftEffect (Ref.new false)
      done <- liftEffect (Ref.new false)
      fiber <- forkAff (attempt (request server "ping" (liftEffect (Ref.write true handled))) *> liftEffect (Ref.write true done))
      Concurrent.anyTime "cancel"
      ran <- liftEffect (Ref.read handled)
      finished <- liftEffect (Ref.read done)
      killFiber (error "stop") fiber
      untilQuiet
      pure (not (ran && not finished))
    equal "verdict" "failed" result.verdict
    holds ("ghost answer fired:\n" <> result.text) (not (contains (Pattern "gets an answer") result.text))
  test "a negative limit stops right away" do
    result <- explore { limit: -1, samples: 0, seed: 1, skip: false } (everyOrder (pure true))
    equal "verdict" "failed" result.verdict
    holds ("unexpected message: " <> result.text) (contains (Pattern "not finished") result.text)
  test "setImmediate and repeating 0 ms intervals don't run after a check ends" do
    fired <- liftEffect (Ref.new 0)
    result <- explore { limit: 1000, samples: 0, seed: 1, skip: false } $ EveryOrder \_ finished -> do
      setImmediate (Ref.modify_ (_ + 1) fired)
      _ <- setInterval 0 (Ref.modify_ (_ + 1) fired)
      finished true
    equal "verdict" { verdict: "checked", text: "1 order" } result
    equal "never fired after completion" 0 =<< liftEffect (Ref.read fired)
  test "Source-DPOR skips independent concurrent steps without wasted runs" do
    result <- explore { limit: 5, samples: 0, seed: 1, skip: true } $ everyOrder do
      for_ (1 .. 8) \i -> do
        ref <- liftEffect (Ref.new 0)
        void $ forkAff do
          Concurrent.anyTime ("work " <> show i)
          liftEffect (Ref.write i ref)
      untilQuiet
      pure true
    equal "independent steps take 1 order" { verdict: "checked", text: "1 order" } result
  test "failure trace minimization strips unrelated detours from counterexamples" do
    result <- explore { limit: 1000, samples: 0, seed: 1, skip: true } $ everyOrder do
      x <- liftEffect (Ref.new 0)
      _ <- forkAff (Concurrent.anyTime "noise 1" *> Concurrent.anyTime "noise 2")
      f1 <- forkAff (Concurrent.anyTime "set 1" *> liftEffect (Ref.write 1 x))
      f2 <- forkAff (Concurrent.anyTime "set 2" *> liftEffect (Ref.write 2 x))
      joinFiber f1
      joinFiber f2
      v <- liftEffect (Ref.read x)
      pure (v == 2)
    equal "verdict" "failed" result.verdict
    holds ("expected minimized trace without noise:\n" <> result.text) (not (contains (Pattern "noise 2") result.text))
  test "outside schedules work that survives process crashes" do
    result <- explore { limit: 1000, samples: 0, seed: 1, skip: true } $ everyOrder do
      survived <- liftEffect (Ref.new false)
      p <- newProcess "worker"
      start p "setup" $ liftEffect $ outside $ void $ later "external callback" (Ref.write true survived)
      crash p
      untilQuiet
      liftEffect (Ref.read survived)
    equal "outside survives crash" "checked" result.verdict
  test "requestUnreliably catches non-idempotent handlers and allows idempotent ones" do
    nonIdempotent <- explore { limit: 1000, samples: 0, seed: 1, skip: true } $ everyOrder do
      charges <- liftEffect (Ref.new 0)
      server <- newProcess "server"
      void $ attempt $ requestUnreliably server "charge" (liftEffect (Ref.modify_ (_ + 1) charges))
      untilQuiet
      liftEffect (Ref.read charges <#> (_ <= 1))
    equal "non-idempotent fails" "failed" nonIdempotent.verdict
    holds ("should mention duplicate:\n" <> nonIdempotent.text) (contains (Pattern "duplicate") nonIdempotent.text)
    seen <- liftEffect (Ref.new Set.empty)
    idempotent <- explore { limit: 1000, samples: 0, seed: 1, skip: true } $ everyOrder do
      count <- liftEffect (Ref.new 0)
      server <- newProcess "server"
      void $ attempt $ requestUnreliably server "ping" (liftEffect (Ref.modify_ (_ + 1) count))
      untilQuiet
      n <- liftEffect (Ref.read count)
      liftEffect (Ref.modify_ (Set.insert n) seen)
      pure true
    equal "idempotent passes" "checked" idempotent.verdict
    equal "sees 0, 1, and 2 deliveries" (Set.fromFoldable [ 0, 1, 2 ]) =<< liftEffect (Ref.read seen)
  test "a process that has crashed gets no answer" do
    result <- explore { limit: 1000, samples: 0, seed: 1, skip: true } $ everyOrder do
      client <- newProcess "client"
      server <- newProcess "server"
      crashed <- liftEffect (Ref.new false)
      wentOn <- liftEffect (Ref.new false)
      start client "asking" do
        _ <- attempt (request server "ping" (Concurrent.anyTime "work"))
        liftEffect (whenM (Ref.read crashed) (Ref.write true wentOn))
      crash client
      liftEffect (Ref.write true crashed)
      untilQuiet
      liftEffect (not <$> Ref.read wentOn)
    equal result.text "checked" result.verdict
  test "partition blocks requests between partitioned processes until healed" do
    cAnswered <- liftEffect (Ref.new false)
    blocked <- explore { limit: 1000, samples: 0, seed: 1, skip: true } $ everyOrder do
      a <- newProcess "a"
      b <- newProcess "b"
      c <- newProcess "c"
      deliveredToB <- liftEffect (Ref.new false)
      answeredByB <- liftEffect (Ref.new false)
      _ <- partition a b
      start a "calling" do
        resB <- attempt (request b "ping-b" (liftEffect (Ref.write true deliveredToB)))
        when (isRight resB) (liftEffect (Ref.write true answeredByB))
        resC <- attempt (request c "ping-c" (pure unit))
        when (isRight resC) (liftEffect (Ref.write true cAnswered))
      untilQuiet
      bDel <- liftEffect (Ref.read deliveredToB)
      bAns <- liftEffect (Ref.read answeredByB)
      pure (not bDel && not bAns)
    equal "partition blocks a <-> b" "checked" blocked.verdict
    equal "partition does not block a <-> c" true =<< liftEffect (Ref.read cAnswered)
    healed <- liftEffect (Ref.new false)
    recovered <- explore { limit: 1000, samples: 0, seed: 1, skip: true } $ everyOrder do
      a <- newProcess "a"
      b <- newProcess "b"
      heal <- partition a b
      liftEffect heal
      start a "calling" do
        res <- attempt (request b "ping" (pure unit))
        when (isRight res) (liftEffect (Ref.write true healed))
      untilQuiet
      pure true
    equal "healed passes" "checked" recovered.verdict
    equal "can answer after heal" true =<< liftEffect (Ref.read healed)
  test "concurrent duplicate heal calls still explore all interleavings under Source-DPOR" do
    let
      runWith skip = do
        outcomes <- liftEffect (Ref.new Set.empty)
        result <- explore { limit: 1000, samples: 0, seed: 1, skip } $ everyOrder do
          a <- newProcess "a"
          b <- newProcess "b"
          heal <- partition a b
          f1Done <- liftEffect (Ref.new false)
          _ <- forkAff (Concurrent.anyTime "heal-1" *> liftEffect (heal *> Ref.write true f1Done))
          _ <- forkAff (Concurrent.anyTime "heal-2" *> liftEffect heal)
          start a "calling" do
            res <- attempt (request b "ping" (pure unit))
            seenF1 <- liftEffect (Ref.read f1Done)
            liftEffect (Ref.modify_ (Set.insert (Tuple (isRight res) seenF1)) outcomes)
          untilQuiet
          pure true
        equal ("verdict skip=" <> show skip) "checked" result.verdict
        liftEffect (Ref.read outcomes)
    all <- runWith false
    skipped <- runWith true
    equal "DPOR matches full search for concurrent heal" all skipped
    holds "observes heal-2 healing before heal-1" (Set.member (Tuple true false) skipped)
  where
  time = do
    Milliseconds now' <- unInstant <$> now
    date <- JSDate.getTime <$> JSDate.now
    pure { now: now', date }

ends :: String -> String -> ((Boolean -> Effect Unit) -> Effect Unit) -> Aff Unit
ends name expected run = test name do
  { text } <- explore { limit: 1000, samples: 0, seed: 1, skip: false } (EveryOrder \_ finished -> run finished)
  equal name expected text

newProgram :: Random -> Effect Program
newProgram random = do
  size <- (3 + _) <$> below random 4
  for (0 .. (size - 1)) \n -> do
    outside <- chance random 25
    when' <- if outside then pure AnyTime else oneOf random [ Immediate, After 5, After 10, After 10, After 20, After 35 ]
    { when: when', startedBy: _ } <<< (_ - 1) <$> below random (n + 1)

type Event = { when :: When, nth :: Int }

startedBy :: Program -> Int -> Array Event
startedBy program nth = filter (\e -> map _.startedBy (index program e.nth) == Just nth) (mapWithIndex (\n e -> { when: e.when, nth: n }) program)

-- | Runs it in the explorer, and says which orders came up.
tried :: Program -> { limit :: Int, samples :: Int, seed :: Int, skip :: Boolean } -> Aff { verdict :: String, text :: String, orders :: Set (Array Int) }
tried program options = do
  orders <- liftEffect (Ref.new Set.empty)
  { verdict, text } <- explore options $ EveryOrder \_ finished -> do
    order <- Ref.new []
    let
      start event = case event.when of
        AnyTime -> void (anyTime (show event.nth) (run event))
        Immediate -> setImmediate (run event)
        After ms -> void (setTimeout ms (run event))
      run { nth } = do
        sofar <- Ref.modify (_ `snoc` nth) order
        for_ (startedBy program nth) start
        when (length sofar == length program) (Ref.modify_ (Set.insert sofar) orders *> finished true)
    for_ (startedBy program (-1)) start
  { verdict, text, orders: _ } <$> liftEffect (Ref.read orders)

type Pending = { event :: Event, id :: Int, due :: Number }

type World = { now :: Number, count :: Int, order :: Array Int, pending :: Array Pending }

type Simulation =
  { due :: (When -> Boolean) -> World -> Array Pending
  , fire :: World -> Pending -> Effect World
  , wait :: World -> Effect World
  , pause :: World -> Effect World
  }

-- | Runs a program in a machine that says what happens next.
simulated :: Random -> (Random -> Simulation -> World -> Effect World) -> Program -> Effect (Array Int)
simulated random machine program = foldM start { now: 0.0, count: 0, order: [], pending: [] } (startedBy program (-1)) >>= go
  where
  go world = if null world.pending then pure world.order else machine random { due, fire, wait, pause } world >>= go
  -- Short ones are more likely.
  upTo ms = (\a b -> toNumber (a * b) / 1000000.0 * ms) <$> below random 1000 <*> below random 1000
  pause world = do
    long <- chance random 50
    time <- if long then upTo 60.0 else pure 0.0
    pure world { now = world.now + time }
  wait world = pause world { now = max world.now (fromMaybe 0.0 (minimum (map _.due world.pending))) }
  start world event = do
    time <- case event.when of
      AnyTime -> upTo 80.0
      Immediate -> pure 0.0
      After ms -> pure (toNumber ms)
    pure world { count = world.count + 1, pending = { event, id: world.count, due: world.now + time } : world.pending }
  fire world one = foldM start world { pending = filter (\p -> p.id /= one.id) world.pending, order = snoc world.order one.event.nth } (startedBy program one.event.nth)
  due kind world = sortWith (\p -> Tuple p.due p.id) (filter (\p -> p.due <= world.now && kind p.event.when) world.pending)

-- | Handles what is due in the order it was due, with steps from outside in between.
plain :: Random -> Simulation -> World -> Effect World
plain random { due, fire, wait } before = do
  world <- wait before
  let outside = due (_ == AnyTime) world
  timerFirst <- chance random 50
  case head (due (_ /= AnyTime) world) of
    Just timer | timerFirst || null outside -> fire world timer
    _ -> oneOf random outside >>= fire world

-- | The three phases of Node's event loop.
node :: Random -> Simulation -> World -> Effect World
node _ { due, fire, wait, pause } = timers >=> between >=> all AnyTime >=> all Immediate
  where
  all kind world = foldM fire world (due (_ == kind) world)
  isTimer kind = kind /= AnyTime && kind /= Immediate
  timers world = case head (due isTimer world) of
    Just { event } -> all event.when world >>= timers
    Nothing -> pure world
  between world = if null (due (_ == Immediate) world) then wait world else pause world
