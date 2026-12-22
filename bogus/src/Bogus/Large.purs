-- | Too much to try all of it. These fail for that, unless `--samples` is given, and
-- | then half of them still do.
module Bogus.Large where

import Prelude

import Control.Parallel (parTraverse_)
import Data.Array (all, modifyAtIndices, replicate, (!!), (..))
import Data.Maybe (Maybe(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, anyTime, everyOrder)
import Proof.Machine (EveryState, Rule, always, canReach, everyState, eventually, fair)

type Counters = Array Int

-- | Ten counters up to 9, so 10^10 states.
counters :: Array (Rule Counters Int) -> EveryState
counters = everyState
  { start: [ replicate 10 0 ]
  , actions: 0 .. 9
  , step: \cs i -> case cs !! i of
      Just c | c < 9 -> modifyAtIndices [ i ] (_ + 1) cs
      _ -> cs
  }

largeButFine :: EveryState
largeButFine = counters [ always "none is above 9" (all (_ <= 9)) ]

deepBug :: EveryState
deepBug = counters [ always "the first two stay below 8" \cs -> not (cs !! 0 >= Just 8 && cs !! 1 >= Just 8) ]

neverSeen :: EveryState
neverSeen = counters [ canReach "one gets to 10" \cs -> cs !! 0 == Just 10 ]

-- | Nothing keeps the first one going.
stopsFarAway :: EveryState
stopsFarAway = counters
  [ fair (_ /= 0)
  , eventually "all are full" (all (_ == 9))
  ]

-- | Five programs of four steps, so more than 10^10 orders.
crowd :: (Ref Int -> Aff Unit) -> (Int -> Boolean) -> EveryOrder
crowd each ok = everyOrder do
  ref <- liftEffect (Ref.new 0)
  parTraverse_ (\n -> anyTime ("arriving " <> show n) *> anyTime "looking" *> each ref *> anyTime "leaving") (1 .. 5)
  ok <$> liftEffect (Ref.read ref)

manyButFine :: EveryOrder
manyButFine = crowd (\ref -> anyTime "adding" *> liftEffect (Ref.modify_ (_ + 1) ref)) (_ == 5)

-- | Only fails if all five read before any of them writes.
allAtOnce :: EveryOrder
allAtOnce = crowd slowly (_ > 1)
  where
  slowly ref = do
    n <- liftEffect (Ref.read ref)
    anyTime "adding"
    liftEffect (Ref.write (n + 1) ref)
