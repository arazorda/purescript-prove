module Orders.Checks where

import Prelude

import Control.Parallel (parTraverse, parTraverse_)
import Data.Array (all, any, filter, length)
import Data.Either (Either(..))
import Data.Foldable (sum)
import Effect (Effect)
import Effect.Aff (attempt, forkAff, joinFiber)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Orders (Answer(..), Status(..), buy)
import Orders.World (World, newWorld, servicesOf)
import Proof.Concurrent (EveryOrder, everyOrder, untilQuiet)
import Proof.Network (crash, newProcess, start)
import Proof.Turso (mayLoseAnswers, rows)

-- | What is in stock, and what is reserved.
count :: World -> Effect { stock :: Int, reserved :: Int }
count { items, orders } = ado
  stock <- sum <<< map _.stock <$> rows items
  reserved <- length <<< filter (\o -> o.status == Awaiting) <$> rows orders
  in { stock, reserved }

-- | The last item is sold once, and nothing is left of the other orders.
soldOnce :: EveryOrder
soldOnce = everyOrder do
  world <- newWorld 1
  answers <- parTraverse (\id -> buy (servicesOf world) 1 { id, item: 1 }) [ "ann", "bob", "cat" ]
  orders <- liftEffect (rows world.orders)
  pure (length (filter (_ == Bought) answers) == 1 && length orders == 1)

-- | The payment is refused twice at the same time, and the item comes back once.
rejectedOnce :: EveryOrder
rejectedOnce = everyOrder do
  world <- newWorld 1
  let services = servicesOf world
  _ <- buy services 1 { id: "ann", item: 1 }
  parTraverse_ services.reject [ "ann", "ann" ]
  liftEffect (count world) <#> (_ == { stock: 1, reserved: 0 })

-- | However answers get lost and wherever the shop crashes, no item is lost or sold twice, and who
-- | was told that it's theirs has it.
nothingLost :: EveryOrder
nothingLost = everyOrder do
  world <- newWorld 1
  told <- liftEffect (Ref.new [])
  shop <- newProcess "shop"
  let
    order services tries id = attempt (buy services tries { id, item: 1 }) >>= case _ of
      Right Bought -> liftEffect (Ref.modify_ (_ <> [ id ]) told)
      _ -> pure unit
  other <- forkAff (order (servicesOf world) 1 "bob")
  start shop "buying" (order (servicesOf world { db = mayLoseAnswers world.db }) 2 "ann")
  crash shop
  joinFiber other
  untilQuiet
  liftEffect do
    { stock, reserved } <- count world
    ids <- Ref.read told
    orders <- rows world.orders
    pure (stock >= 0 && stock + reserved == 1 && all (\id -> any (\o -> o.id == id) orders) ids)
