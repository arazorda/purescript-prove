-- | Races on something that only JavaScript knows about, so nobody sees that these steps
-- | have to do with each other.
module Bogus.Drivers where

import Prelude

import Control.Parallel (parTraverse_)
import Effect (Effect)
import Effect.Class (liftEffect)
import Proof.Concurrent (EveryOrder, anyTime, everyOrder)

foreign import data Store :: Type
foreign import newStore :: Effect Store
foreign import load :: Store -> Effect Int
foreign import save :: Store -> Int -> Effect Unit

lostUpdate :: EveryOrder
lostUpdate = everyOrder do
  store <- liftEffect newStore
  let
    deposit n = do
      anyTime "loading"
      balance <- liftEffect (load store)
      anyTime "saving"
      liftEffect (save store (balance + n))
  parTraverse_ deposit [ 1, 10 ]
  liftEffect (load store) <#> (_ == 11)
