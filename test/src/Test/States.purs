-- | Compares the search through a machine's states with a much simpler one, on small random
-- | machines. Whether something happens eventually is decided here by trying every set of
-- | states a run could stay in forever.
module Test.States where

import Prelude

import Data.Array (all, any, concatMap, elem, filter, length, mapWithIndex, nub, null, range, replicate, sort, updateAt, (..))
import Data.Either (Either(..), isLeft)
import Data.Foldable (for_)
import Data.Generic.Rep (class Generic)
import Data.Int (pow)
import Data.Int.Bits (xor, (.&.))
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Show.Generic (genericShow)
import Data.String (Pattern(..), contains)
import Data.Traversable (for, sequence)
import Data.Tuple (Tuple)
import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Effect.Exception.Unsafe (unsafeThrow)
import Proof.Machine (EveryState(..), Rule, always, canReach, canonical, counterexample, eachStep, escapeMermaid, eventually, everyState, fair, findTrace, follows, leadsTo, onlyWhile, settles, small, stateGraph, stateGraphWith, stopsOnlyWhen, stronglyFair, traceDiagram, values, valuesFrom)
import Proof.Machine.Forever (at)
import Proof.Machine.Search (Result, Settings, changes)
import Test.Random (Random, below, chance, newRandom)
import Test.Report (equal, holds, report, test)

data Kind = Always | EachStep | StopsOnlyWhen | CanReach | Eventually | LeadsTo | Settles

derive instance Eq Kind

-- | States and actions are numbers, and these say what is true of each.
type Random' =
  { actions :: Int
  , next :: Array (Array Int)
  , start :: Array Int
  , state :: Array Boolean
  , since :: Array Boolean
  , step :: Array (Array Boolean)
  , fair :: Array { strong :: Boolean, has :: Array Boolean }
  , inside :: Array Boolean
  }

main :: Effect Unit
main = report do
  random <- liftEffect (newRandom 1)
  compared random "always" Always 3000
  compared random "eachStep" EachStep 3000
  compared random "stopsOnlyWhen" StopsOnlyWhen 3000
  compared random "canReach" CanReach 3000
  test "eventually looks for a way around states where a strongly fair action is possible" do
    { verdict } <- liftEffect (check Eventually aroundFairness { limit: 1000, samples: 0, seed: 1 })
    equal "aroundFairness" "failed" verdict
  compared random "eventually" Eventually 3000
  compared random "leadsTo" LeadsTo 3000
  compared random "settles" Settles 3000
  symmetryReduction random
  depthBoundedValues
  mermaidDiagrams
  recordDiffing
  edgeCases

compared :: Random -> String -> Kind -> Int -> Aff Unit
compared random name kind runs = test (name <> " is decided as by a simpler search") do
  results <- for (1 .. runs) \_ -> do
    m <- liftEffect (machine random kind)
    let right = if simply kind m then "checked" else "failed"
    { verdict } <- liftEffect (check kind m { limit: 1000, samples: 0, seed: 1 })
    equal (show m) right verdict
    -- Only looks at a few states, and tries the rest at random.
    limit <- liftEffect (below random 3)
    seed <- liftEffect (below random 1000)
    part <- liftEffect (check kind m { limit: 1 + limit, samples: 20, seed: 1 + seed })
    let missed = part.verdict /= "failed" && right == "failed"
    unless (missed || kind == CanReach) (equal (show m) (right == "failed") (part.verdict == "failed"))
    pure { right, missed }
  let
    count f = length (filter f results)
    failed = count (\r -> r.right == "failed")
    missed = count _.missed
  holds (show failed <> " of " <> show runs <> " failed") (failed > 100 && failed < runs - 100)
  holds ("random runs missed " <> show missed <> " of " <> show failed) (missed * 100 <= failed)

machine :: Random -> Kind -> Effect Random'
machine random kind = do
  size <- (1 + _) <$> below random 6
  actions <- (1 + _) <$> below random 4
  let
    times :: forall a. Int -> Effect a -> Effect (Array a)
    times n = sequence <<< replicate n
    some n = times n <<< chance random
  next <- for (range 0 (size - 1)) \state -> times actions do
    stays <- chance random 45
    if stays then pure state else below random size
  starts <- below random 4
  start <- times (if starts == 0 then 2 else 1) (below random size)
  state <- some size (if elem kind [ Always, StopsOnlyWhen ] then 80 else 35)
  since <- some size 40
  step <- times size (some size 85)
  groups <- below random 4
  fair <- times groups ({ strong: _, has: _ } <$> chance random 50 <*> some actions 55)
  limited <- below random 4
  inside <- some size (if limited == 0 then 75 else 100)
  pure { actions, next, start, state, since, step, fair, inside }

-- | It can go round between 1 and 2 forever, but only by staying away from 0, where a
-- | strongly fair action leads out. Random machines are hardly ever like this.
aroundFairness :: Random'
aroundFairness =
  { actions: 3
  , next: [ [ 0, 3, 1 ], [ 2, 1, 0 ], [ 1, 2, 2 ], [ 3, 3, 3 ] ]
  , start: [ 1 ]
  , state: [ false, false, false, true ]
  , since: []
  , step: []
  , fair: [ { strong: false, has: [ true, false, false ] }, { strong: true, has: [ false, true, false ] } ]
  , inside: [ true, true, true, true ]
  }

check :: Kind -> Random' -> Settings -> Effect Result
check kind m settings = case everyState { start: m.start, actions: range 0 (m.actions - 1), step: at <<< at m.next } rules of
  EveryState run -> run settings
  where
  rules = [ rule, onlyWhile (at m.inside) ] <> (m.fair <#> \{ strong, has } -> (if strong then stronglyFair else fair) (at has))

  rule :: Rule Int Int
  rule = case kind of
    Always -> always "" (at m.state)
    EachStep -> eachStep "" \before _ after -> at (at m.step before) after
    StopsOnlyWhen -> stopsOnlyWhen "" (at m.state)
    CanReach -> canReach "" (at m.state)
    Eventually -> eventually "" (at m.state)
    LeadsTo -> leadsTo "" (at m.since) (at m.state)
    Settles -> settles "" (at m.state)

-- | The simple version.
simply :: Kind -> Random' -> Boolean
simply kind m = case kind of
  Always -> all good reached
  CanReach -> any good reached
  EachStep -> reached # all \s -> all (\{ to } -> at (at m.step s) to) (steps s)
  StopsOnlyWhen -> reached # all \s -> not (at m.inside s) || not (null (steps s)) || good s
  Eventually -> lasting m.start (not <<< good)
  LeadsTo -> lasting (filter (at m.since) reached) (not <<< good)
  Settles -> lasting m.start (const true)
  where
  good = at m.state
  steps s
    | at m.inside s = filter (\{ to } -> to /= s) (mapWithIndex { action: _, to: _ } (at m.next s))
    | otherwise = []
  reached = closure (const true) m.start
  closure allowed from = grow (nub (filter allowed from))
    where
    grow seen = case filter (\s -> allowed s && not (elem s seen)) (concatMap (map _.to <<< steps) seen) of
      [] -> seen
      more -> grow (nub (seen <> more))
  lasting from allowed = subsets (closure (\s -> at m.inside s && allowed s) from) # all \set -> all good set || not (canStay set)
  -- Can a run stay in exactly these states forever, going through all of them?
  canStay set = all (\s -> length (closure within [ s ]) == length set) set && all isFair m.fair
    where
    within s = elem s set
    isFair { strong, has } = taken || not (if strong then any possible set else all possible set)
      where
      taken = any (any (\{ action, to } -> within to && at has action) <<< steps) set
      possible = any (at has <<< _.action) <<< steps

-- | Without the empty one.
subsets :: Array Int -> Array (Array Int)
subsets xs =
  if null xs then []
  else (1 .. (pow 2 (length xs) - 1)) <#> \bits ->
    map _.x (filter (\{ i } -> bits .&. pow 2 i /= 0) (mapWithIndex { i: _, x: _ } xs))

recordDiffing :: Aff Unit
recordDiffing = test "changes diffs top-level record fields accurately" do
  -- Nested records
  equal "nested record change"
    "a: { x: 1, y: 9 }"
    (changes (show { a: { x: 1, y: 2 }, b: 3 }) (show { a: { x: 1, y: 9 }, b: 3 }))
  equal "deeply nested record change"
    "a: { x: { p: 1, q: 3 }, y: 2 }"
    (changes (show { a: { x: { p: 1, q: 2 }, y: 2 }, b: 3 }) (show { a: { x: { p: 1, q: 3 }, y: 2 }, b: 3 }))
  equal "sibling field with unchanged nested record"
    "b: 4"
    (changes (show { a: { x: 1, y: 2 }, b: 3 }) (show { a: { x: 1, y: 2 }, b: 4 }))

  -- Arrays of records and parenthesized values
  equal "array of records changed"
    "items: [{ x: 1, y: 9 },{ x: 3, y: 4 }]"
    (changes (show { items: [ { x: 1, y: 2 }, { x: 3, y: 4 } ], n: 2 }) (show { items: [ { x: 1, y: 9 }, { x: 3, y: 4 } ], n: 2 }))
  equal "other field changed alongside array of records"
    "n: 3"
    (changes (show { items: [ { x: 1, y: 2 }, { x: 3, y: 4 } ], n: 2 }) (show { items: [ { x: 1, y: 2 }, { x: 3, y: 4 } ], n: 3 }))
  equal "parenthesized Just record"
    "a: (Just { x: 1, y: 9 })"
    (changes (show { a: Just { x: 1, y: 2 }, b: 3 }) (show { a: Just { x: 1, y: 9 }, b: 3 }))

  -- Strings containing field-like separators, quotes, escapes, and brackets
  equal "string containing comma-field pattern"
    "a: \"hello, b: 2\""
    (changes (show { a: "hello, b: 1", b: 1 }) (show { a: "hello, b: 2", b: 1 }))
  equal "string with escaped quote before comma-field pattern"
    "a: \"x\\\", b: 2\""
    (changes (show { a: "x\", b: 1", b: 1 }) (show { a: "x\", b: 2", b: 1 }))
  equal "string ending in escaped backslash"
    "b: 2"
    (changes (show { a: "\\", b: 1 }) (show { a: "\\", b: 2 }))
  equal "string with unbalanced brackets"
    "b: 2"
    (changes (show { a: "{[(, b: 1", b: 1 }) (show { a: "{[(, b: 1", b: 2 }))

  -- Char literals and identifiers with primes
  equal "char literal with double quote"
    "b: 2"
    (changes (show { a: '"', b: 1 }) (show { a: '"', b: 2 }))
  equal "char literal with escaped single quote"
    "b: 2"
    (changes (show { a: '\'', b: 1 }) (show { a: '\'', b: 2 }))
  equal "char literal with escaped backslash"
    "b: 2"
    (changes (show { a: '\\', b: 1 }) (show { a: '\\', b: 2 }))
  equal "char literal with open brace"
    "b: 2"
    (changes (show { a: '{', b: 1 }) (show { a: '{', b: 2 }))
  equal "identifiers with prime apostrophes"
    "b: Bar'"
    (changes "{ a: Foo', b: Baz' }" "{ a: Foo', b: Bar' }")
  equal "field names with prime apostrophes"
    "y': 3"
    (changes "{ x': 1, y': 2 }" "{ x': 1, y': 3 }")

  -- Quoted field names
  equal "non-word field names from Show"
    "c d: 3"
    (changes (show { "a-b": 1, "c d": 2 }) (show { "a-b": 1, "c d": 3 }))
  equal "quoted field names containing comma"
    "\"c\": 3"
    (changes "{ \"a, b\": 1, \"c\": 2 }" "{ \"a, b\": 1, \"c\": 3 }")

  -- Unchanged records, empty records, and non-record states
  equal "unchanged record returns after"
    "{ a: 1, b: 2 }"
    (changes "{ a: 1, b: 2 }" "{ a: 1, b: 2 }")
  equal "empty record returns after"
    "{}"
    (changes (show {}) (show {}))
  equal "non-record Int states"
    "2"
    (changes (show 1) (show 2))
  equal "non-record array of records"
    "[{ x: 1, y: 9 }]"
    (changes (show [ { x: 1, y: 2 } ]) (show [ { x: 1, y: 9 } ]))
  equal "braced non-record expression"
    "{ a: 1 } + { b: 3 }"
    (changes "{ a: 1 } + { b: 2 }" "{ a: 1 } + { b: 3 }")
  equal "non-record to record transition"
    "{ a: 1, b: 2 }"
    (changes "Init" "{ a: 1, b: 2 }")

  -- End-to-end through everyState counterexample output
  let
    nestedMachine = everyState
      { start: [ { a: { x: 1, y: 2 }, b: 3 } ]
      , actions: [ unit ]
      , step: \s _ -> s { a { y = 9 } }
      }
      [ always "y stays small" \s -> s.a.y < 5 ]
  case nestedMachine of
    EveryState run -> do
      res <- liftEffect (run { limit: 100, samples: 0, seed: 1 })
      equal "nested counterexample verdict" "failed" res.verdict
      holds ("expected clean nested diff in:\n" <> res.text) (contains (Pattern "     a: { x: 1, y: 9 }") res.text)
      holds ("unexpected garbled diff in:\n" <> res.text) (not (contains (Pattern "     y: 9 }") res.text))

edgeCases :: Aff Unit
edgeCases = test "negative samples, non-positive limits, and empty start terminate cleanly" do
  let
    endless = everyState
      { start: [ 0 ]
      , actions: [ 1 ]
      , step: (+)
      }
      [ always "non-negative" (_ >= 0) ]
    runMachine m settings = case m of
      EveryState run -> liftEffect (run settings)

  -- Negative samples must not loop forever
  negSamples <- runMachine endless { limit: 5, samples: -1, seed: 1 }
  equal "negative samples verdict" "failed" negSamples.verdict
  holds ("expected not finished message:\n" <> negSamples.text) (contains (Pattern "not finished:") negSamples.text)

  -- Zero and negative limits with non-positive samples
  zeroLimit <- runMachine endless { limit: 0, samples: 0, seed: 1 }
  equal "zero limit verdict" "failed" zeroLimit.verdict
  holds ("expected not finished message:\n" <> zeroLimit.text) (contains (Pattern "not finished:") zeroLimit.text)

  negLimit <- runMachine endless { limit: -5, samples: -3, seed: 1 }
  equal "negative limit and samples verdict" "failed" negLimit.verdict
  holds ("expected not finished message:\n" <> negLimit.text) (contains (Pattern "not finished:") negLimit.text)

  -- Non-positive limit with positive samples still samples cleanly
  negLimitSampled <- runMachine endless { limit: -5, samples: 3, seed: 1 }
  equal "negative limit with samples verdict" "sampled" negLimitSampled.verdict
  equal "negative limit with samples text" "0 states and 3 random runs" negLimitSampled.text

  -- The strict cap includes initial states. A partial expansion cannot
  -- supply a dead end to a liveness rule.
  let wide = { start: [ 0 ], actions: range 1 100000, step: \_ a -> if a == 1 then a else unsafeThrow "exceeded budget" }
  capped <- runMachine (everyState wide [ eventually "unknown" (const false) ]) { limit: 1, samples: 0, seed: 1 }
  equal "hard cap" 1 capped.discovered
  equal "partial frontier" 0 capped.expanded
  equal "unknown liveness" "limit" capped.reason
  let negative = { start: [ 0 ], actions: [ unit ], step: \_ _ -> -1 }
  case findTrace negative [ canonical (\n -> max n (-n)), always "at start" (_ == 0) ] 2 of
    Right (Just { start, steps: [ step ] }) -> do
      equal "concrete start" start step.from
      equal "trace replays" (negative.step start step.action) step.to
    _ -> holds "missing concrete witness" false

  let
    brokenStart = everyState { start: [ -1 ], actions: [ 1 ], step: (+) } [ always "non-negative" (_ >= 0) ]
  brokenRes <- runMachine brokenStart { limit: -1, samples: -1, seed: 1 }
  equal "broken start verdict" "failed" brokenRes.verdict
  equal "no starting state examined" 0 brokenRes.discovered
  equal "limit before start" "limit" brokenRes.reason

  -- Empty start states: universal rules check 0 states, canReach fails
  let
    emptyUniversal = everyState { start: [] :: Array Int, actions: [ 1 ], step: (+) } [ always "anything" (const false), eventually "anything" (const false) ]
    emptyReach = everyState { start: [] :: Array Int, actions: [ 1 ], step: (+) } [ canReach "something" (const true) ]
  emptyOk <- runMachine emptyUniversal { limit: 10, samples: 0, seed: 1 }
  equal "empty start universal verdict" "checked" emptyOk.verdict
  equal "empty start universal text" "0 states" emptyOk.text

  emptyOkNeg <- runMachine emptyUniversal { limit: -1, samples: -1, seed: 1 }
  equal "empty start negative settings verdict" "checked" emptyOkNeg.verdict
  equal "empty start negative settings text" "0 states" emptyOkNeg.text

  emptyFail <- runMachine emptyReach { limit: 10, samples: 0, seed: 1 }
  equal "empty start canReach verdict" "failed" emptyFail.verdict
  equal "empty start canReach text" "\"something\" is true in none of the 0 states" emptyFail.text

-- | Tests for symmetry reduction (`canonical`), including state-count collapse,
-- | self-loop canonicalization, and randomized agreement with the brute-force oracle.
symmetryReduction :: Random -> Aff Unit
symmetryReduction random = do
  test "canonical collapses 3! = 6x symmetric states and preserves rules" do
    let
      swap i j xs = case xs # mapWithIndex (\k x -> if k == i then at xs j else if k == j then at xs i else x) of
        ys -> ys
      permMachine =
        { start: [ { slots: [ 1, 2, 3 ], phase: 0 } ]
        , actions: [ "Swap01", "Swap12", "Swap02", "Advance" ]
        , step: \s act -> case act of
            "Swap01" -> s { slots = swap 0 1 s.slots }
            "Swap12" -> s { slots = swap 1 2 s.slots }
            "Swap02" -> s { slots = swap 0 2 s.slots }
            "Advance" | s.phase < 2 -> s { phase = s.phase + 1 }
            _ -> s
        }
      permRules =
        [ always "phase in bounds" \s -> s.phase >= 0 && s.phase <= 2
        , canReach "final phase" \s -> s.phase == 2
        , follows "phase counter" { start: [ 0 ], actions: [ unit ], step: \p _ -> if p < 2 then p + 1 else p } _.phase
        , fair (_ == "Advance")
        , eventually "reaches final phase" \s -> s.phase == 2
        ]
      runMachine m opts = case m of
        EveryState run -> liftEffect (run opts)
      settings = { limit: 1000, samples: 0, seed: 1 }

    unreduced <- runMachine (everyState permMachine permRules) settings
    reduced <- runMachine (everyState permMachine (permRules <> [ canonical \s -> s { slots = sort s.slots } ])) settings
    equal "unreduced verdict" "checked" unreduced.verdict
    equal "unreduced state count (3! * 3 = 18)" "18 states" unreduced.text
    equal "reduced verdict" "checked" reduced.verdict
    equal "reduced state count (6x smaller = 3)" "3 states" reduced.text

    -- 3 interchangeable workers advancing independently from 0 to 3: 4^3 = 64 -> C(6,3) = 20 states.
    let
      workerMachine =
        { start: [ [ 0, 0, 0 ] ]
        , actions: [ 0, 1, 2 ]
        , step: \ws i ->
            let
              cur = at ws i
            in
              if cur < 3 then fromMaybe ws (updateAt i (cur + 1) ws) else ws
        }
      workerRules =
        [ always "bounded" (all (\w -> w >= 0 && w <= 3))
        , stopsOnlyWhen "all done" (all (_ == 3))
        , eachStep "monotone" \a _ b -> all (_ >= 0) b && length a == length b
        , fair (const true)
        , eventually "all done" (all (_ == 3))
        ]
    workersFull <- runMachine (everyState workerMachine workerRules) settings
    workersCanon <- runMachine (everyState workerMachine (workerRules <> [ canonical sort ])) settings
    equal "workers unreduced" "checked" workersFull.verdict
    equal "workers unreduced states" "64 states" workersFull.text
    equal "workers canonical" "checked" workersCanon.verdict
    equal "workers canonical states" "20 states" workersCanon.text

    -- What stands for a state has to be like it for each rule, and stand for itself.
    let
      twoWorkers = { start: [ { a: 0, b: 0 } ], actions: [ true, false ], step: \s isA -> if isA then s { a = min 5 (s.a + 1) } else s { b = min 5 (s.b + 1) } }
      wrongly rule = runMachine (everyState twoWorkers [ canonical \s -> { a: min 4 s.a, b: min 4 s.b }, rule ]) settings
    for_ [ always "below 5" (_.a >>> (_ < 5)), eventually "gets to 5" (_.a >>> (_ == 5)), onlyWhile (_.a >>> (_ < 5)) ] \rule -> do
      hides <- wrongly rule
      equal hides.text "failed" hides.verdict
      holds hides.text (contains (Pattern "tells apart, such as this one:\n") hides.text)
    drifts <- runMachine (everyState { start: [ 0 ], actions: [ unit ], step: \s _ -> min 9 (s + 3) } [ canonical \s -> max 0 (s - 1) ]) settings
    holds drifts.text (contains (Pattern "changes a state again") drifts.text)

    -- Multiple `canonical` rules compose left-to-right.
    let
      multiMachine =
        { start: [ { pair: [ 2, 1 ], tag: 1 } ]
        , actions: [ "Swap", "FlipTag" ]
        , step: \s act -> case act of
            "Swap" -> s { pair = [ at s.pair 1, at s.pair 0 ] }
            "FlipTag" -> s { tag = 1 - s.tag }
            _ -> s
        }
    multiFull <- runMachine (everyState multiMachine [ always "ok" (const true) ]) settings
    multiCanon <- runMachine (everyState multiMachine [ always "ok" (const true), canonical \s -> s { pair = sort s.pair }, canonical \s -> s { tag = 0 } ]) settings
    equal "multi unreduced" "4 states" multiFull.text
    equal "multi composed canonical" "1 state" multiCanon.text

    -- Canonical self-loop edge cases (`after /= state` with `canon after == canon state`):
    let
      -- 0 and 1 are symmetric (canon 0 = canon 1 = 0); action 0 swaps 0 <-> 1, action 1 jumps to 2.
      selfLoopMachine =
        { start: [ 0 ]
        , actions: [ 0, 1 ]
        , step: \s a -> case s, a of
            0, 0 -> 1
            1, 0 -> 0
            0, 1 -> 2
            1, 1 -> 2
            _, _ -> s
        }
      canonZero = canonical \s -> if s == 1 then 0 else s
      swapOnly = { start: [ 0 ], actions: [ 0 ], step: \s _ -> 1 - s }

    -- 1. `stopsOnlyWhen` must NOT treat a canonical self-loop as a deadlock.
    notStuck <- runMachine (everyState swapOnly [ stopsOnlyWhen "never stops" (const false), canonZero ]) settings
    equal "canonical self-loop is not stuck" "checked" notStuck.verdict
    equal "canonical self-loop state count" "1 state" notStuck.text

    -- 2. `eachStep` must still be checked on the concrete transition `0 -> 1`.
    stepViolated <- runMachine (everyState swapOnly [ eachStep "no swap" \a _ b -> a == b, canonZero ]) settings
    equal "canonical self-loop checks eachStep" "failed" stepViolated.verdict
    holds ("expected concrete after state 1 in:\n" <> stepViolated.text) (contains (Pattern "     1") stepViolated.text)

    -- 3. `eventually` with a fair group covering both swap and exit must detect the infinite 0 <-> 1 loop.
    fairLoop <- runMachine (everyState selfLoopMachine [ eventually "reaches 2" (_ == 2), fair (const true), canonZero ]) settings
    equal "canonical self-loop catches fair infinite loop" "failed" fairLoop.verdict
    holds ("expected repeating cycle in:\n" <> fairLoop.text) (contains (Pattern "this can go on forever:") fairLoop.text)

  comparedCanonical random "always (canonical)" Always 500
  comparedCanonical random "eachStep (canonical)" EachStep 500
  comparedCanonical random "stopsOnlyWhen (canonical)" StopsOnlyWhen 500
  comparedCanonical random "canReach (canonical)" CanReach 500
  comparedCanonical random "eventually (canonical)" Eventually 500
  comparedCanonical random "leadsTo (canonical)" LeadsTo 500
  comparedCanonical random "settles (canonical)" Settles 500

-- | Generates a random machine symmetric under the involution `s <-> s `xor` 1`,
-- | so `canonical (\s -> s .&. (-2))` is a valid symmetry reduction.
symmetricMachine :: Random -> Kind -> Effect Random'
symmetricMachine random kind = do
  pairs <- (1 + _) <$> below random 3
  let
    size = pairs * 2
    flipState s = xor s 1

    times :: forall a. Int -> Effect a -> Effect (Array a)
    times n = sequence <<< replicate n
    some n = times n <<< chance random
  actions <- (1 + _) <$> below random 4
  evenNext <- for (range 0 (pairs - 1)) \p ->
    let
      s = p * 2
    in
      times actions do
        stays <- chance random 40
        if stays then pure s else below random size
  let
    next = range 0 (size - 1) <#> \s ->
      if s .&. 1 == 0 then at evenNext (s / 2)
      else map flipState (at evenNext (s / 2))
  starts <- below random 4
  start <- times (if starts == 0 then 2 else 1) (below random size)
  evenState <- some pairs (if elem kind [ Always, StopsOnlyWhen ] then 80 else 35)
  evenSince <- some pairs 40
  evenStep <- times pairs (some size 85)
  let
    state = range 0 (size - 1) <#> \s -> at evenState (s / 2)
    since = range 0 (size - 1) <#> \s -> at evenSince (s / 2)
    step = range 0 (size - 1) <#> \s ->
      let
        row = at evenStep (s / 2)
      in
        if s .&. 1 == 0 then row
        else range 0 (size - 1) <#> \t -> at row (flipState t)
  groups <- below random 4
  fair <- times groups ({ strong: _, has: _ } <$> chance random 50 <*> some actions 55)
  limited <- below random 4
  evenInside <- some pairs (if limited == 0 then 75 else 100)
  let inside = range 0 (size - 1) <#> \s -> at evenInside (s / 2)
  pure { actions, next, start, state, since, step, fair, inside }

checkCanonical :: Kind -> Random' -> Settings -> Effect Result
checkCanonical kind m settings = case everyState { start: m.start, actions: range 0 (m.actions - 1), step: at <<< at m.next } rules of
  EveryState run -> run settings
  where
  rules = [ rule, onlyWhile (at m.inside), canonical (\s -> s .&. (-2)) ] <> (m.fair <#> \{ strong, has } -> (if strong then stronglyFair else fair) (at has))

  rule :: Rule Int Int
  rule = case kind of
    Always -> always "" (at m.state)
    EachStep -> eachStep "" \before _ after -> at (at m.step before) after
    StopsOnlyWhen -> stopsOnlyWhen "" (at m.state)
    CanReach -> canReach "" (at m.state)
    Eventually -> eventually "" (at m.state)
    LeadsTo -> leadsTo "" (at m.since) (at m.state)
    Settles -> settles "" (at m.state)

comparedCanonical :: Random -> String -> Kind -> Int -> Aff Unit
comparedCanonical random name kind runs = test (name <> " agrees with brute-force oracle") do
  results <- for (1 .. runs) \_ -> do
    m <- liftEffect (symmetricMachine random kind)
    let right = if simply kind m then "checked" else "failed"
    { verdict } <- liftEffect (checkCanonical kind m { limit: 1000, samples: 0, seed: 1 })
    equal (show m) right verdict
    limit <- liftEffect (below random 2)
    seed <- liftEffect (below random 1000)
    part <- liftEffect (checkCanonical kind m { limit: 1 + limit, samples: 20, seed: 1 + seed })
    let missed = part.verdict /= "failed" && right == "failed"
    unless (missed || kind == CanReach) (equal (show m) (right == "failed") (part.verdict == "failed"))
    pure { right, missed }
  let
    count f = length (filter f results)
    failed = count (\r -> r.right == "failed")
    missed = count _.missed
  holds (show failed <> " of " <> show runs <> " failed") (failed > 20 && failed < runs - 20)
  holds ("random runs missed " <> show missed <> " of " <> show failed) (missed * 50 <= failed)

data MyList a = MyNil | MyCons a (MyList a)

derive instance Eq a => Eq (MyList a)
derive instance Ord a => Ord (MyList a)
derive instance Generic (MyList a) _
instance Show a => Show (MyList a) where
  show x = genericShow x

data MyTree a = MyLeaf | MyNode (MyTree a) a (MyTree a)

derive instance Eq a => Eq (MyTree a)
derive instance Ord a => Ord (MyTree a)
derive instance Generic (MyTree a) _
instance Show a => Show (MyTree a) where
  show x = genericShow x

data Rose a = Rose a (Array (Rose a))

derive instance Eq a => Eq (Rose a)
derive instance Ord a => Ord (Rose a)
derive instance Generic (Rose a) _
instance Show a => Show (Rose a) where
  show x = genericShow x

data MutPing = EndPing | ToPong MutPong

derive instance Eq MutPing
derive instance Ord MutPing
derive instance Generic MutPing _
instance Show MutPing where
  show x = genericShow x

data MutPong = EndPong | ToPing MutPing

derive instance Eq MutPong
derive instance Ord MutPong
derive instance Generic MutPong _
instance Show MutPong where
  show x = genericShow x

data Wrap1 a = Wrap1 a

derive instance Eq a => Eq (Wrap1 a)
derive instance Generic (Wrap1 a) _
instance Show a => Show (Wrap1 a) where
  show = genericShow

data Wrap2 a = Wrap2 a

derive instance Eq a => Eq (Wrap2 a)
derive instance Generic (Wrap2 a) _
instance Show a => Show (Wrap2 a) where
  show = genericShow

data Wrap3 a = Wrap3 a

derive instance Eq a => Eq (Wrap3 a)
derive instance Generic (Wrap3 a) _
instance Show a => Show (Wrap3 a) where
  show = genericShow

data Mode = On | Off | Auto

derive instance Generic Mode _

data NestedAction
  = Plain
  | WithMaybeTuple (Maybe (Tuple Int String))
  | WithEither (Either Boolean Char)
  | WithRecord { flag :: Boolean, tag :: Maybe Ordering }

derive instance Eq NestedAction
derive instance Ord NestedAction
derive instance Generic NestedAction _

depthBoundedValues :: Aff Unit
depthBoundedValues = test "depth-bounded Values terminates on recursive types and preserves nested non-recursive types" do
  -- Recursive List at depth -1, 0, 1, 2
  equal "MyList Boolean at depth -1" ([] :: Array (MyList Boolean)) (valuesFrom small { depth = -1 })
  equal "MyList Boolean at depth 0" [ MyNil ] (valuesFrom small { depth = 0 } :: Array (MyList Boolean))
  equal "MyList Boolean at depth 1"
    [ MyNil, MyCons false MyNil, MyCons true MyNil ]
    (valuesFrom small { depth = 1 })
  let listsDepth2 = values :: Array (MyList Boolean)
  equal "MyList Boolean at depth 2 count" 7 (length listsDepth2)
  equal "MyList Boolean at depth 2 unique" 7 (length (nub listsDepth2))

  -- Recursive binary Tree at depth -1, 0, 1, 2
  equal "MyTree Unit at depth -1" ([] :: Array (MyTree Unit)) (valuesFrom small { depth = -1 })
  equal "MyTree Unit at depth 0" [ MyLeaf ] (valuesFrom small { depth = 0 } :: Array (MyTree Unit))
  equal "MyTree Unit at depth 1"
    [ MyLeaf, MyNode MyLeaf unit MyLeaf ]
    (valuesFrom small { depth = 1 })
  let unitTrees2 = values :: Array (MyTree Unit)
  equal "MyTree Unit at depth 2 count" 5 (length unitTrees2)
  equal "MyTree Unit at depth 2 unique" 5 (length (nub unitTrees2))

  let boolTrees2 = values :: Array (MyTree Boolean)
  equal "MyTree Boolean at depth 2 count (1 + 2 * 3 * 3 = 19)" 19 (length boolTrees2)
  equal "MyTree Boolean at depth 2 unique" 19 (length (nub boolTrees2))

  -- Recursive type through Array (rose tree) terminates cleanly
  equal "Rose Unit at depth 0" [ Rose unit [] ] (valuesFrom small { longest = 1, depth = 0 })
  equal "Rose Unit at depth 1" [ Rose unit [], Rose unit [ Rose unit [] ] ] (valuesFrom small { longest = 1, depth = 1 })

  -- Mutually recursive Generic types terminate cleanly
  let ping0 = [ EndPing, ToPong EndPong ]
  equal "MutPing at depth 0" ping0 (valuesFrom small { depth = 0 })
  let ping1 = ping0 <> [ ToPong (ToPing EndPing), ToPong (ToPing (ToPong EndPong)) ]
  equal "MutPing at depth 1" ping1 (valuesFrom small { depth = 1 })

  -- Nested non-recursive Generic types still enumerate completely with `small`
  let nested = values :: Array NestedAction
  equal "NestedAction count (1 + 22 + 4 + 8 = 35)" 35 (length nested)
  equal "NestedAction unique" 35 (length (nub nested))
  equal "3-layer Generic wrapper over primitive"
    [ Wrap1 (Wrap2 (Wrap3 false)), Wrap1 (Wrap2 (Wrap3 true)) ]
    (values :: Array (Wrap1 (Wrap2 (Wrap3 Boolean))))
  equal "layers of Generic types don't count as depth" 7
    (length (values :: Array (Maybe (Wrap1 (Wrap2 (Wrap3 (Wrap1 (Wrap2 (Wrap3 (Either Ordering Mode))))))))))

mermaidDiagrams :: Aff Unit
mermaidDiagrams = test "Mermaid export renders escaped state graphs, safety traces, and liveness lassos" do
  -- Special character escaping
  let escaped = escapeMermaid "# \"hi\" [a] {b} (c) | <d>\r\ne\nf"
  equal "escapeMermaid encodes quotes, newlines, brackets, pipes, angle brackets, and #"
    "#35; #quot;hi#quot; #91;a#93; #123;b#125; #40;c#41; #124; #60;d#62;<br/>e<br/>f"
    escaped

  -- Small machine state graph with start and failing states
  let
    counter =
      { start: [ 0 ]
      , actions: [ "Inc" ]
      , step: \n _ -> if n < 2 then n + 1 else n
      }
    graph = stateGraph 10 counter [ always "under 2" (_ < 2) ]
  holds ("starts with flowchart TD:\n" <> graph) (contains (Pattern "flowchart TD\n") graph)
  holds ("contains node s0:\n" <> graph) (contains (Pattern "  s0[\"0\"]") graph)
  holds ("contains node s2:\n" <> graph) (contains (Pattern "  s2[\"2\"]") graph)
  holds ("contains escaped Inc edge:\n" <> graph) (contains (Pattern "  s0 -->|\"#quot;Inc#quot;\"| s1") graph)
  holds ("marks start state:\n" <> graph) (contains (Pattern "  class s0 start") graph)
  holds ("marks failing state:\n" <> graph) (contains (Pattern "  class s2 failing") graph)

  -- Bounded state graph respects limit and marks truncation
  let limited = stateGraph 2 counter []
  holds ("notes truncation:\n" <> limited) (contains (Pattern "%% truncated at 2 states") limited)
  holds ("includes s1:\n" <> limited) (contains (Pattern "  s1[\"1\"]") limited)
  holds ("omits s2:\n" <> limited) (not (contains (Pattern "  s2[") limited))

  -- Custom failing predicate and special characters in records/actions
  let
    tricky =
      { start: [ { msg: "a [b]\nc", n: 0 } ]
      , actions: [ "go | {1}" ]
      , step: \s _ -> if s.n == 0 then { msg: "done \"ok\"", n: 1 } else s
      }
    trickyGraph = stateGraphWith { limit: 10, failing: \s -> s.n == 1 } tricky []
  holds ("escapes braces and brackets in node:\n" <> trickyGraph) (contains (Pattern "#123; msg: #quot;a #91;b#93;\\nc#quot;, n: 0 #125;") trickyGraph)
  holds ("escapes pipe and braces in edge:\n" <> trickyGraph) (contains (Pattern "#124; #123;1#125;") trickyGraph)
  holds ("marks custom failing state:\n" <> trickyGraph) (contains (Pattern "  class s1 failing") trickyGraph)

  -- Safety counterexample trace (no cycle)
  case counterexample 10 counter [ always "under 2" (_ < 2) ] of
    Right (Just diag) -> do
      holds ("safety diagram starts with flowchart TD:\n" <> diag) (contains (Pattern "flowchart TD\n") diag)
      holds ("safety diagram has numbered prefix edges:\n" <> diag) (contains (Pattern "s0 -->|\"1: #quot;Inc#quot;\"| s1") diag && contains (Pattern "s1 -->|\"2: #quot;Inc#quot;\"| s2") diag)
      holds ("safety diagram marks failing node:\n" <> diag) (contains (Pattern "  class s2 failing") diag)
      holds ("safety diagram has no cycle arrows:\n" <> diag) (not (contains (Pattern "==>") diag))
    _ -> holds "expected safety counterexample diagram" false

  -- Passing machine yields Nothing for counterexample
  equal "passing machine has no counterexample" (Right Nothing) (counterexample 10 counter [ always "bounded" (_ <= 2) ])

  -- Liveness lasso cycle (prefix + repeating cycle edges)
  let
    pingPong =
      { start: [ 0 ]
      , actions: [ "Enter", "Ping", "Pong" ]
      , step: \s a -> case s, a of
          0, "Enter" -> 1
          1, "Ping" -> 2
          2, "Pong" -> 1
          _, _ -> s
      }
    livenessRules = [ eventually "reaches 3" (_ == 3), fair (const true) ]
  case findTrace pingPong livenessRules 20 of
    Right (Just trace) -> do
      equal "lasso starts at 0" 0 trace.start
      equal "lasso prefix length" 1 (length trace.steps)
      case trace.cycle of
        Nothing -> holds "expected repeating cycle in lasso" false
        Just loop -> do
          equal "lasso cycle length" 2 (length loop)
          let diag = traceDiagram trace
          holds ("lasso diagram has prefix arrow:\n" <> diag) (contains (Pattern "s0 -->|\"1: #quot;Enter#quot;\"| s1") diag)
          holds ("lasso diagram has thick cycle arrows:\n" <> diag) (contains (Pattern "s1 ==>|\"2: #quot;Ping#quot;\"| s2") diag && contains (Pattern "s2 ==>|\"3: #quot;Pong#quot;\"| s1") diag)
          holds ("lasso diagram styles cycle nodes:\n" <> diag) (contains (Pattern "  class s1,s2 cycle") diag)
          holds ("lasso diagram styles cycle edges:\n" <> diag) (contains (Pattern "  linkStyle 1 stroke:") diag && contains (Pattern "  linkStyle 2 stroke:") diag)
    _ -> holds "expected liveness lasso trace" false

  -- Canonical self-loop lasso renders cleanly as a self-loop cycle
  let
    swapMachine = { start: [ 0 ], actions: [ "Swap" ], step: \s _ -> 1 - s }
    swapRules = [ eventually "reaches 2" (_ == 2), fair (const true), canonical (\_ -> 0) ]
  case counterexample 10 swapMachine swapRules of
    Right (Just diag) -> do
      holds ("canonical self-loop cycle arrow:\n" <> diag) (contains (Pattern "s0 ==>|\"1: #quot;Swap#quot;\"| s0") diag)
      holds ("canonical self-loop cycle class:\n" <> diag) (contains (Pattern "  class s0 cycle") diag)
    _ -> holds "expected canonical self-loop lasso diagram" false

  -- Canonical stateGraph collapses symmetric states and keeps self-loop edge
  let swapGraph = stateGraph 10 swapMachine [ canonical (\_ -> 0) ]
  holds ("canonical stateGraph has single node:\n" <> swapGraph) (contains (Pattern "  s0[\"0\"]") swapGraph && not (contains (Pattern "  s1[") swapGraph))
  holds ("canonical stateGraph has self-loop:\n" <> swapGraph) (contains (Pattern "  s0 -->|\"#quot;Swap#quot;\"| s0") swapGraph)

  -- EachStep counterexample and stopping liveness counterexample
  case counterexample 10 counter [ eachStep "no step" \a _ b -> a == b ] of
    Right (Just diag) -> do
      holds ("eachStep diagram has failing step:\n" <> diag) (contains (Pattern "s0 -->|\"1: #quot;Inc#quot;\"| s1") diag)
      holds ("eachStep diagram marks failing state:\n" <> diag) (contains (Pattern "  class s1 failing") diag)
    _ -> holds "expected eachStep counterexample diagram" false

  case counterexample 10 counter [ eventually "reaches 5" (_ == 5) ] of
    Right (Just diag) -> do
      holds ("stopping liveness diagram has no cycle arrow:\n" <> diag) (not (contains (Pattern "==>") diag))
      holds ("stopping liveness diagram marks stopping state failing:\n" <> diag) (contains (Pattern "  class s0 failing") diag)
    _ -> holds "expected stopping liveness counterexample diagram" false

  -- What `step` throws, and what is left when there are more states than it may look at
  let throwing = counter { step = \n _ -> if n < 1 then n + 1 else unsafeThrow "too far" }
  case findTrace throwing [] 10 of
    Right (Just trace) -> do
      equal "throwing reason" "fails with \"too far\" in the last step:" trace.reason
      equal "throwing steps" 2 (length trace.steps)
    _ -> holds "expected a trace to what throws" false
  let throwingGraph = stateGraph 10 throwing []
  holds ("marks what throws:\n" <> throwingGraph) (contains (Pattern "  class s1 failing") throwingGraph)
  holds "a limit isn't the same as nothing being wrong" (isLeft (counterexample 1 counter [ always "under 2" (_ < 2) ]))
