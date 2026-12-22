-- | A server that sells seats. It asks the database and a payment service, and the page asks
-- | it again when no answer comes.
module Tickets where

import Prelude

import Data.Array (null)
import Data.Foldable (for_)
import Effect.Aff (Aff)

type Order = { id :: String, seat :: Int, paid :: Boolean }

-- | What happens in one transaction.
type Queries =
  { orders :: { seat :: Int } -> Aff (Array Order)
  , unpaid :: Aff (Array Order)
  -- | False if the order or the seat is there already.
  , reserve :: Order -> Aff Boolean
  , markPaid :: { id :: String } -> Aff Unit
  }

type Services =
  { transaction :: forall a. (Queries -> Aff a) -> Aff a
  -- | Asked again with the same key, it doesn't take the money again.
  , charge :: { key :: String } -> Aff Unit
  }

data Answer = Bought | Taken

derive instance Eq Answer

buy :: Services -> { id :: String, seat :: Int } -> Aff Answer
buy services { id, seat } = do
  mine <- services.transaction \queries -> do
    new <- queries.reserve { id, seat, paid: false }
    if new then pure true
    else queries.orders { seat } <#> \orders -> not (null orders) && map _.id orders == [ id ]
  if mine then Bought <$ finish services id else pure Taken

finish :: Services -> String -> Aff Unit
finish services id = do
  services.charge { key: id }
  services.transaction \queries -> queries.markPaid { id }

-- | When the server starts, for orders that a crash has left in the middle.
recover :: Services -> Aff Unit
recover services = do
  orders <- services.transaction _.unpaid
  for_ orders \order -> finish services order.id
