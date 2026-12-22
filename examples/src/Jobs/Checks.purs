module Jobs.Checks where

import Prelude

import Data.Array (all, any, filter, length)
import Jobs (Action(..), Job(..), update)
import Proof.Machine (EveryState, always, eachStep, everyState, eventually, fair, settles, small, stopsOnlyWhen, stronglyFair, valuesFrom)

workers :: Array Int
workers = [ 1, 2 ]

-- | A lease may expire again and again, so for a job to get done, some worker has to be
-- | fast enough now and then.
queue :: EveryState
queue = everyState
  { start: [ [ Waiting, Waiting, Waiting ] ]
  , actions: valuesFrom small { ints = workers }
  , step: update
  }
  [ always "a worker has one job at a time" \jobs -> all (\w -> length (filter (_ == Leased w) jobs) <= 1) workers
  , eachStep "done jobs stay done" \before _ after -> done after >= done before
  , stopsOnlyWhen "all is done" (all (_ == Done))
  , fair case _ of
      Take _ -> true
      _ -> false
  , stronglyFair case _ of
      Finish _ -> true
      _ -> false
  , eventually "all is done" (all (_ == Done))
  , settles "nobody is at work" (not <<< any leased)
  ]
  where
  done = length <<< filter (_ == Done)
  leased = case _ of
    Leased _ -> true
    _ -> false
