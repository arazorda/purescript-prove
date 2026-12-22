module Bogus.Machines where

import Prelude

import Data.Generic.Rep (class Generic)
import Data.Show.Generic (genericShow)
import Partial.Unsafe (unsafeCrashWith)
import Proof.Machine (EveryState, Rule, againAndAgain, always, canReach, eachStep, everyState, eventually, fair, follows, leadsTo, onlyWhile, settles, small, stopsOnlyWhen, stronglyFair, values, valuesFrom)

data Light = Red | Green | Broken

derive instance Eq Light
derive instance Ord Light
derive instance Generic Light _
instance Show Light where
  show = genericShow

data Action = Switch | Break | Repair | Count Int

derive instance Eq Action
derive instance Generic Action _
instance Show Action where
  show = genericShow

type State = { light :: Light, count :: Int, note :: String }

-- | Counts up to 3.
update :: State -> Action -> State
update s = case _ of
  Switch | s.light == Red -> s { light = Green }
  Switch | s.light == Green -> s { light = Red }
  Break | s.light == Green -> s { light = Broken, note = "a, b: {" }
  Repair | s.light == Broken -> s { light = Red, note = "" }
  Count n | n > 0, s.count + n <= 3 -> s { count = s.count + n }
  _ -> s

machine :: Array (Rule State Action) -> EveryState
machine = everyState { start: [ { light: Red, count: 0, note: "" } ], actions: values, step: update }

brokenState :: EveryState
brokenState = machine [ always "it never breaks after counting to 2" \s -> not (s.light == Broken && s.count == 2) ]

brokenAtTheStart :: EveryState
brokenAtTheStart = machine [ always "it is green" \s -> s.light == Green ]

brokenStep :: EveryState
brokenStep = machine [ eachStep "it counts one by one" \a _ b -> b.count <= a.count + 1 ]

-- | The design counts one by one.
skipsAhead :: EveryState
skipsAhead = machine [ follows "a counter" { start: [ 0 ], actions: [ unit ], step: \n _ -> n + 1 } _.count ]

startsElsewhere :: EveryState
startsElsewhere = machine [ follows "a counter from 1" { start: [ 1 ], actions: [ unit ], step: \n _ -> n + 1 } _.count ]

stuck :: EveryState
stuck = everyState { start: [ { light: Red, count: 0, note: "" } ], actions: [ Switch, Break ], step: update }
  [ stopsOnlyWhen "it is off" \_ -> false ]

unreachable :: EveryState
unreachable = machine [ canReach "a count of 4" \s -> s.count == 4 ]

-- | Nothing says that anybody counts.
stops :: EveryState
stops = machine [ eventually "it counts to 3" \s -> s.count == 3 ]

-- | The light can go on and off forever.
goesRound :: EveryState
goesRound = machine
  [ fair (_ == Switch)
  , fair (_ == Repair)
  , eventually "it breaks" \s -> s.light == Broken
  ]

-- | It can only break while it is green, and that isn't always the case.
weaklyFair :: EveryState
weaklyFair = machine
  [ fair (_ == Switch)
  , fair (_ == Repair)
  , fair (_ == Break)
  , eventually "it breaks" \s -> s.light == Broken
  ]

staysBroken :: EveryState
staysBroken = machine
  [ fair (_ == Switch)
  , leadsTo "it works again" (\s -> s.light == Broken) (\s -> s.light /= Broken)
  ]

notAgain :: EveryState
notAgain = machine
  [ stronglyFair (_ == Switch)
  , againAndAgain "it is green" \s -> s.light == Green
  ]

neverSettles :: EveryState
neverSettles = machine
  [ fair (_ == Switch)
  , fair (_ == Repair)
  , settles "it isn't red" \s -> s.light /= Red
  ]

endless :: EveryState
endless = everyState { start: [ 0 ], actions: [ 1 ], step: (+) } [ always "it is a number" \n -> n == n ]

throws :: EveryState
throws = everyState { start: [ 0 ], actions: [ 1 ], step: \n k -> if n == 2 then unsafeCrashWith "three" else n + k }
  [ always "it is small" (_ < 10) ]

outsideTheLimit :: EveryState
outsideTheLimit = everyState { start: [ 0 ], actions: [ 1 ], step: (+) }
  [ onlyWhile (_ < 5), always "it is less than 5" (_ < 5) ]

fairAboutNothing :: EveryState
fairAboutNothing = everyState { start: [ 0 ], actions: valuesFrom small { ints = [ 1, 2 ] }, step: \n k -> min 5 (n + k) }
  [ fair (_ == 3), eventually "it gets to 5" (_ == 5) ]

noRules :: EveryState
noRules = machine [ fair (_ == Switch) ]

nowhereToStart :: EveryState
nowhereToStart = everyState { start: [], actions: [ 1 ], step: (+) } [ always "it is less than 5" (_ < 5) ]
