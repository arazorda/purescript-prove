-- | Paying a web shop: a page that tries again when no answer comes, and a server that
-- | asks a payment service.
module Payments where

import Prelude

import Data.Either (either)
import Data.Maybe (Maybe(..))
import Effect.Aff (Aff, attempt)

type Shop =
  { save :: { order :: String, paid :: Boolean } -> Aff Unit
  , unpaid :: Aff (Array String)
  -- | Asked again with the same key, the service doesn't take the money again.
  , charge :: { key :: String } -> Aff Unit
  }

-- | Writes down what it is about to do, so that `recover` can finish it.
pay :: Shop -> String -> Aff Unit
pay shop order = do
  shop.save { order, paid: false }
  finish shop order

finish :: Shop -> String -> Aff Unit
finish shop order = do
  shop.charge { key: order }
  shop.save { order, paid: true }

-- | Asks at most so many times. Nothing says that it wasn't paid if there is no answer.
persistently :: forall a. Int -> Aff a -> Aff (Maybe a)
persistently tries ask
  | tries <= 0 = pure Nothing
  | otherwise = attempt ask >>= either (\_ -> persistently (tries - 1) ask) (pure <<< Just)
