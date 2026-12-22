-- | Nothing is wrong here, but there is too much to try all of it. These only pass with
-- | `--samples`.
module Bogus.Large where

import Prelude

import Control.Parallel (parTraverse_)
import Data.Array (all, modifyAtIndices, replicate, (..))
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, anyTime, everyOrder)
import Proof.Machine (EveryState, always, everyState)

-- | Ten counters up to 9, so 10^10 states.
counters :: EveryState
counters = everyState
  { start: [ replicate 10 0 ]
  , actions: 0 .. 9
  , step: \cs i -> modifyAtIndices [ i ] (min 9 <<< (_ + 1)) cs
  }
  [ always "none is above 9" (all (_ <= 9)) ]

-- | Five programs of three steps, so more than 10^8 orders.
crowd :: EveryOrder
crowd = everyOrder do
  visits <- liftEffect (Ref.new 0)
  let visit = anyTime "visiting" *> liftEffect (Ref.modify_ (_ + 1) visits)
  parTraverse_ (\_ -> visit *> visit *> visit) (1 .. 5)
  pure true
