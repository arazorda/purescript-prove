-- | A shop with a limited stock that writes everything in batches, as with Turso. A batch can't look
-- | at something and then decide, so the rules are in its SQL.
module Orders where

import Prelude

import Data.Either (Either(..))
import Effect.Aff (Aff, attempt, throwError)

type Order = { id :: String, item :: Int, status :: Status }

data Status = Awaiting | Rejected

derive instance Eq Status

data Refused = AlreadyOrdered | NothingLeft

type Services =
  -- | Saves the order and takes the item from the stock, or does neither.
  { order :: { id :: String, item :: Int } -> Aff (Either Refused Unit)
  -- | Puts the item back if the order was still waiting for its payment.
  , reject :: String -> Aff Unit
  }

data Answer = Bought | SoldOut

derive instance Eq Answer

-- | Asks at most so many times. The order keeps its id, so if it is there already, it is because an
-- | earlier try went through without an answer.
buy :: Services -> Int -> { id :: String, item :: Int } -> Aff Answer
buy services tries order = attempt (services.order order) >>= case _ of
  Right (Left NothingLeft) -> pure SoldOut
  Right _ -> pure Bought
  Left e
    | tries > 1 -> buy services (tries - 1) order
    | otherwise -> throwError e
