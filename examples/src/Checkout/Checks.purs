module Checkout.Checks where

import Prelude

import Checkout (Action(..), Cart, Status(..), update)
import Data.Generic.Rep (class Generic)
import Data.Maybe (Maybe(..), maybe)
import Data.Show.Generic (genericShow)
import Proof.Machine (EveryState, always, canReach, eachStep, everyState, fair, leadsTo, stopsOnlyWhen, values)

-- | The page, and what the bank knows about it.
type World = { cart :: Cart, request :: Maybe Int, charged :: Int }

data Event = User Action | Bank Boolean

derive instance Generic Event _
instance Show Event where
  show = genericShow

happen :: World -> Event -> World
happen world = case _ of
  -- Only the bank answers.
  User (Answered _) -> world
  User action ->
    let
      cart = update world.cart action
      pays = cart.status == Paying && world.cart.status /= Paying
    in
      world { cart = cart, request = if pays then Just cart.items else world.request }
  Bank accepts -> case world.request of
    Nothing -> world
    Just items -> world
      { cart = update world.cart (Answered accepts)
      , request = Nothing
      , charged = world.charged + if accepts then items else 0
      }

checkout :: EveryState
checkout = everyState
  { start: [ { cart: { items: 0, status: Shopping }, request: Nothing, charged: 0 } ]
  , actions: values
  , step: happen
  }
  [ canReach "a paid order" \w -> w.cart.status == Paid
  , always "what is charged is what was ordered" \w -> w.charged == if w.cart.status == Paid then w.cart.items else 0
  , always "the bank is asked for what is in the cart" \w -> maybe true (_ == w.cart.items) w.request
  , eachStep "a paid order doesn't change" \before _ after -> before.cart.status /= Paid || after == before
  , stopsOnlyWhen "it is paid" \w -> w.cart.status == Paid
  , fair case _ of
      Bank _ -> true
      User _ -> false
  , leadsTo "the bank's answer" (\w -> w.cart.status == Paying) (\w -> w.cart.status /= Paying)
  ]
