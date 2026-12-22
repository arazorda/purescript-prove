module Payments.Checks where

import Prelude

import Data.Array (fromFoldable, nub, snoc)
import Data.Map as Map
import Data.Foldable (traverse_)
import Effect.Aff (Aff, forkAff)
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Payments (Shop, finish, pay, persistently)
import Proof.Concurrent (EveryOrder, anyTime, everyOrder, untilQuiet)
import Proof.Network (crash, newProcess, request, start)

-- | What outlives the server: its disk, and what the payment service did.
type World = { orders :: Ref (Map.Map String Boolean), charges :: Ref (Array String), shop :: Shop }

newWorld :: Aff World
newWorld = liftEffect do
  orders <- Ref.new Map.empty
  charges <- Ref.new []
  pure
    { orders
    , charges
    , shop:
        { save: \{ order, paid } -> anyTime ("saves that it is " <> if paid then "paid" else "ordered") *> liftEffect
            (Ref.modify_ (Map.insertWith (||) order paid) orders)
        , unpaid: liftEffect (Ref.read orders <#> fromFoldable <<< Map.keys <<< Map.filter not)
        , charge: \{ key } -> anyTime "charges" *> liftEffect (Ref.modify_ (\c -> nub (c `snoc` key)) charges)
        }
    }

-- | However often it asks, and wherever the server crashes, it is paid once and the shop
-- | knows about it.
paidOnce :: EveryOrder
paidOnce = everyOrder do
  { orders, charges, shop } <- newWorld
  server <- newProcess "server"
  _ <- forkAff do
    crash server
    start server "starting again" (shop.unpaid >>= traverse_ (finish shop))
  _ <- persistently 2 (request server "paying" (pay shop "a"))
  untilQuiet
  charged <- liftEffect (Ref.read charges)
  known <- liftEffect (Ref.read orders)
  pure (charged == fromFoldable (Map.keys known) && Map.isEmpty (Map.filter not known))
