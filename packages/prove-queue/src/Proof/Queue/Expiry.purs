-- | Things that expire. That happens outside of any process, so that it still does when the one
-- | that started it has crashed. The result of each takes it back.
module Proof.Queue.Expiry (expiresAfter, expiresAnyTime) where

import Prelude

import Data.Int (toNumber)
import Data.Maybe (Maybe(..))
import Data.Time.Duration (Milliseconds(..))
import Effect (Effect)
import Effect.Aff (delay, error, killFiber, launchAff_, runAff)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Network (later, outside)

-- | The name is for showing an order.
expiresAnyTime :: String -> Effect Unit -> Effect (Effect Unit)
expiresAnyTime name onExpire = do
  cancel <- Ref.new (pure unit)
  outside (later name onExpire >>= flip Ref.write cancel)
  pure (join (Ref.read cancel))

-- | In so many milliseconds, or later.
expiresAfter :: Int -> Effect Unit -> Effect (Effect Unit)
expiresAfter ms onExpire = do
  fiberRef <- Ref.new Nothing
  cancelled <- Ref.new false
  outside do
    fiber <- runAff (\_ -> pure unit) do
      delay (Milliseconds (toNumber ms))
      liftEffect (unlessM (Ref.read cancelled) onExpire)
    Ref.write (Just fiber) fiberRef
  pure do
    Ref.write true cancelled
    Ref.read fiberRef >>= case _ of
      Nothing -> pure unit
      Just fiber -> do
        Ref.write Nothing fiberRef
        outside (launchAff_ (killFiber (error "cancelled") fiber))
