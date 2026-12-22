-- | Compares the search through a machine's states with a much simpler one, on small random
-- | machines. Whether something happens eventually is decided here by trying every set of
-- | states a run could stay in forever.
module Test.States where

import Prelude

import Data.Array (all, any, concatMap, elem, filter, length, mapWithIndex, nub, null, range, replicate, (..))
import Data.Int (pow)
import Data.Int.Bits ((.&.))
import Data.Maybe (Maybe(..))
import Data.String (Pattern(..), contains)
import Data.Traversable (for, sequence)
import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Proof.Machine (EveryState(..), Rule, always, canReach, eachStep, eventually, everyState, fair, leadsTo, onlyWhile, settles, stopsOnlyWhen, stronglyFair)
import Proof.Machine.Forever (at)
import Proof.Machine.Search (Settings, changes)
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

check :: Kind -> Random' -> Settings -> Effect { verdict :: String, text :: String }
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

  -- Violation on start state is still caught even with non-positive limit/samples
  let
    brokenStart = everyState { start: [ -1 ], actions: [ 1 ], step: (+) } [ always "non-negative" (_ >= 0) ]
  brokenRes <- runMachine brokenStart { limit: -1, samples: -1, seed: 1 }
  equal "broken start verdict" "failed" brokenRes.verdict
  holds ("expected broken rule in:\n" <> brokenRes.text) (contains (Pattern "doesn't hold:") brokenRes.text)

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
