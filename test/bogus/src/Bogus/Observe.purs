module Bogus.Observe where

import Prelude
import Effect.Aff (forkAff)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, everyOrder, anyTime, always, untilQuiet)
import Proof.Network (newProcess, start, crash, onCrash)

watched :: EveryOrder
watched = everyOrder do
  n <- liftEffect (Ref.new 0)
  ready <- liftEffect (Ref.new false)
  always "ready after the first event" do
    whenStep <- Ref.modify (_ + 1) n
    value <- Ref.read ready
    pure (whenStep /= 2 || value)
  _ <- forkAff (anyTime "A" *> liftEffect (Ref.write true ready))
  _ <- forkAff (anyTime "B")
  untilQuiet
  pure true

ordered :: EveryOrder
ordered = everyOrder do
  process <- newProcess "worker"
  ref <- liftEffect (Ref.new 0)
  let
    register name id = start process name do
      anyTime name
      liftEffect (void (onCrash (Ref.write id ref)))
  register "A" 1
  register "B" 2
  untilQuiet
  crash process
  x <- liftEffect (Ref.read ref)
  pure (x == 2)

type Race = EveryOrder

missedCheck :: Race
missedCheck = everyOrder (pure false)
