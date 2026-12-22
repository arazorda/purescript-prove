module Bogus.Networks where

import Prelude

import Data.Either (isLeft)
import Effect.Aff (Aff, attempt, bracket, forkAff)
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, anyTime, everyOrder, untilQuiet)
import Proof.Network (crash, newProcess, onCrash, partition, request, requestUnreliably, start)

charge :: Ref Int -> Aff Unit
charge charges = anyTime "charges" *> liftEffect (Ref.modify_ (_ + 1) charges)

-- | No answer doesn't mean that it wasn't done.
askedTwice :: EveryOrder
askedTwice = everyOrder do
  charges <- liftEffect (Ref.new 0)
  server <- newProcess "server"
  let ask = request server "paying" (charge charges)
  void (attempt ask) *> void (attempt ask)
  liftEffect (Ref.read charges <#> (_ < 2))

alwaysAnswers :: EveryOrder
alwaysAnswers = everyOrder do
  server <- newProcess "server"
  request server "looking" (pure true)

-- | A crash doesn't wait for finalizers.
cleansUp :: EveryOrder
cleansUp = everyOrder do
  open <- liftEffect (Ref.new 0)
  server <- newProcess "server"
  start server "working" (bracket (liftEffect (Ref.write 1 open)) (\_ -> liftEffect (Ref.write 0 open)) \_ -> anyTime "works")
  _ <- forkAff (crash server)
  untilQuiet
  liftEffect (Ref.read open <#> (_ == 0))

-- | Only what is in the process stops, and what is outside hears about it.
staysConnected :: EveryOrder
staysConnected = everyOrder do
  open <- liftEffect (Ref.new false)
  server <- newProcess "server"
  start server "connecting" $ liftEffect do
    Ref.write true open
    void (onCrash (Ref.write false open))
  crash server
  liftEffect (Ref.read open)

-- | A network that can deliver a request twice breaks a non-idempotent handler.
notIdempotent :: EveryOrder
notIdempotent = everyOrder do
  charges <- liftEffect (Ref.new 0)
  server <- newProcess "server"
  void (attempt (requestUnreliably server "paying" (charge charges)))
  untilQuiet
  liftEffect (Ref.read charges <#> (_ < 2))

-- | A network partition causes both nodes to believe the other is down and elect themselves.
splitBrain :: EveryOrder
splitBrain = everyOrder do
  leaders <- liftEffect (Ref.new 0)
  left <- newProcess "left"
  right <- newProcess "right"
  _ <- forkAff (void (partition left right))
  let
    elect me peer = start me "checking peer" do
      res <- attempt (request peer "heartbeat" (pure unit))
      when (isLeft res) (liftEffect (Ref.modify_ (_ + 1) leaders))
  elect left right
  elect right left
  untilQuiet
  liftEffect (Ref.read leaders <#> (_ <= 1))

-- | A second fiber calling the same `heal` effect can heal the partition before the first one does.
secondHealAlsoHeals :: EveryOrder
secondHealAlsoHeals = everyOrder do
  a <- newProcess "a"
  b <- newProcess "b"
  heal <- partition a b
  f1Healed <- liftEffect (Ref.new false)
  bad <- liftEffect (Ref.new false)
  _ <- forkAff (anyTime "heal-1" *> liftEffect (heal *> Ref.write true f1Healed))
  _ <- forkAff (anyTime "heal-2" *> liftEffect heal)
  start a "calling" do
    res <- attempt (request b "ping" (pure unit))
    when (not (isLeft res)) do
      firstDone <- liftEffect (Ref.read f1Healed)
      unless firstDone (liftEffect (Ref.write true bad))
  untilQuiet
  liftEffect (not <$> Ref.read bad)
