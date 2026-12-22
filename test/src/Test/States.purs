-- | Compares the search through a machine's states with a much simpler one, on small random
-- | machines. Whether something happens eventually is decided here by trying every set of
-- | states a run could stay in forever.
module Test.States where

import Prelude

import Data.Array (all, any, concatMap, elem, filter, length, mapWithIndex, nub, null, range, replicate, (..))
import Data.Int (pow)
import Data.Int.Bits ((.&.))
import Data.Traversable (for, sequence)
import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Proof.Machine (EveryState(..), Rule, always, canReach, eachStep, eventually, everyState, fair, leadsTo, onlyWhile, settles, stopsOnlyWhen, stronglyFair)
import Proof.Machine.Forever (at)
import Proof.Machine.Search (Settings)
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
