module Checkout where

import Prelude

import Data.Generic.Rep (class Generic)
import Data.Show.Generic (genericShow)

data Status = Shopping | Paying | Declined | Paid

derive instance Eq Status
derive instance Ord Status
derive instance Generic Status _
instance Show Status where
  show = genericShow

type Cart = { items :: Int, status :: Status }

data Action = Add | Remove | Pay | Answered Boolean

derive instance Eq Action
derive instance Generic Action _
instance Show Action where
  show = genericShow

update :: Cart -> Action -> Cart
update cart = case _ of
  Add | open, cart.items < 3 -> cart { items = cart.items + 1 }
  Remove | open, cart.items > 0 -> cart { items = cart.items - 1 }
  Pay | open, cart.items > 0 -> cart { status = Paying }
  Answered accepted | cart.status == Paying -> cart { status = if accepted then Paid else Declined }
  _ -> cart
  where
  open = cart.status == Shopping || cart.status == Declined
