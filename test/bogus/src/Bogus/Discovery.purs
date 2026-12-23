module Bogus.Discovery (prime', missedState) where

import Prelude
import Bogus.Observe (Race)
import Proof.Concurrent (everyOrder)
import Proof.Machine as M

type Safety = M.EveryState

missedState :: Safety
missedState = M.everyState { start: [ 0 ], actions: [ 0 ], step: const identity } [ M.always "oops" (const false) ]

prime' :: Race
prime' = everyOrder (pure true)

hidden :: Race
hidden = everyOrder (pure true)
