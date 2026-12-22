-- | Checks of concurrent programs. `purs-prove` runs each `EveryOrder` in this
-- | project once for every order in which its steps can happen, on the real `Aff`.
module Proof.Concurrent (EveryOrder(..), everyOrder, anyTime, untilQuiet, choose, always) where

import Prelude

import Data.Either (Either(..), either)
import Effect (Effect)
import Effect.Aff (Aff, effectCanceler, makeAff, nonCanceler, runAff_)
import Effect.Class (liftEffect)
import Effect.Exception (Error)

-- | What `purs-prove` calls: with what to do when it fails, and when it ends.
newtype EveryOrder = EveryOrder ((Error -> Effect Unit) -> (Boolean -> Effect Unit) -> Effect Unit)

-- | The program has to finish with `true` in every order. It fails the check if it
-- | throws, if one of its fibers does, or if it waits for something that can't happen
-- | any more.
-- |
-- | Everything it needs from the outside, such as requests, has to be replaced with
-- | steps made by `anyTime`. Timers may fire late, but never early.
everyOrder :: Aff Boolean -> EveryOrder
everyOrder program = EveryOrder \failed finished -> runAff_ (either failed finished) program

-- | Waits for something that takes an unknown time, such as a request. The name is for
-- | showing an order.
anyTime :: String -> Aff Unit
anyTime name = makeAff \done -> effectCanceler <$> anyTimeImpl name (done (Right unit))

-- | Waits until nothing else can happen, to look at how things end up. Something that
-- | goes on forever, such as asking again every second, never gets quiet.
untilQuiet :: Aff Unit
untilQuiet = makeAff \done -> nonCanceler <$ untilQuietImpl (done (Right unit))

-- | Any of these, each tried in turn: what a server may answer, or an input.
choose :: forall a. Show a => String -> Array a -> Aff a
choose name options = liftEffect (chooseImpl name (map show options) options)

-- | From here on, this has to be true after every step.
always :: String -> Effect Boolean -> Aff Unit
always name condition = liftEffect (alwaysImpl name condition)

foreign import anyTimeImpl :: String -> Effect Unit -> Effect (Effect Unit)
foreign import untilQuietImpl :: Effect Unit -> Effect Unit
foreign import chooseImpl :: forall a. String -> Array String -> Array a -> Effect a
foreign import alwaysImpl :: String -> Effect Boolean -> Effect Unit
