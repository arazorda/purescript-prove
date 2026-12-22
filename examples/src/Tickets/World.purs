-- | What `Tickets` works with, for checks: a database, and a service that takes money.
module Tickets.World where

import Prelude

import Data.Array (elem, snoc)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime)
import Proof.Database (Isolation(..), Table, insertIfNew, newDatabase, select, table, transaction, unique, update)
import Tickets (Order, Services)

type World = { services :: Services, orders :: Table String Order, charged :: Ref (Array String) }

newWorld :: Aff World
newWorld = do
  db <- newDatabase
  orders <- table db "orders" _.id [ unique _.seat ] []
  charged <- liftEffect (Ref.new [])
  let
    services :: Services
    services =
      { transaction: \run -> transaction db ReadCommitted \tx -> run
          { orders: \{ seat } -> select tx orders \o -> o.seat == seat
          , unpaid: select tx orders (not <<< _.paid)
          , reserve: insertIfNew tx orders
          , markPaid: \{ id } -> void (update tx orders (\o -> o.id == id) _ { paid = true })
          }
      , charge: \{ key } -> anyTime ("charges " <> key) *> liftEffect
          (Ref.modify_ (\done -> if elem key done then done else done `snoc` key) charged)
      }
  pure { services, orders, charged }
