-- | What cli/explore gives to a check, and how it runs one.
module Test.Explorer (Result, anyTime, explore, setImmediate, unwatched) where

import Prelude

import Control.Promise (Promise, toAffE)
import Effect (Effect)
import Effect.Aff (Aff)
import Proof.Concurrent (EveryOrder)

type Result = { verdict :: String, text :: String }

explore :: { limit :: Int, samples :: Int, seed :: Int, skip :: Boolean } -> EveryOrder -> Aff Result
explore options check = toAffE (exploreImpl options check)

foreign import exploreImpl :: { limit :: Int, samples :: Int, seed :: Int, skip :: Boolean } -> EveryOrder -> Effect (Promise Result)

-- | The modules that may keep something nobody watches.
foreign import unwatched :: Array String

-- | The result cancels it.
foreign import anyTime :: String -> Effect Unit -> Effect (Effect Unit)

foreign import setImmediate :: Effect Unit -> Effect Unit
