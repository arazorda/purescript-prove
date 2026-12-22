module Tickets.Checks where

import Prelude

import Control.Parallel (parTraverse)
import Data.Array (all, filter, length)
import Data.Maybe (Maybe(..))
import Effect.Aff (forkAff)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Payments (persistently)
import Proof.Concurrent (EveryOrder, everyOrder, untilQuiet)
import Proof.Database (rows)
import Proof.Network (crash, newProcess, request, start)
import Tickets (Answer(..), buy, recover)
import Tickets.World (newWorld)

-- | One of them gets the seat, and only that one pays.
soldOnce :: EveryOrder
soldOnce = everyOrder do
  { services, orders, charged } <- newWorld
  answers <- parTraverse (\id -> buy services { id, seat: 1 }) [ "ann", "bob", "cat" ]
  sold <- liftEffect (rows orders)
  paid <- liftEffect (Ref.read charged)
  pure (length (filter (_ == Bought) answers) == 1 && map _.id sold == paid && all _.paid sold)

-- | However often the page asks, and wherever the server crashes, who pays has a seat and
-- | who has a seat pays, once.
paidOnce :: EveryOrder
paidOnce = everyOrder do
  { services, orders, charged } <- newWorld
  server <- newProcess "server"
  _ <- forkAff (crash server *> start server "recovering" (recover services))
  answer <- persistently 2 (request server "buying" (buy services { id: "ann", seat: 1 }))
  untilQuiet
  sold <- liftEffect (rows orders)
  paid <- liftEffect (Ref.read charged)
  pure (answer /= Just Taken && map _.id sold == paid && all _.paid sold)
