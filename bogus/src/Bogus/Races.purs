module Bogus.Races where

import Prelude

import Control.Alt ((<|>))
import Control.Parallel (parTraverse_, parallel, sequential)
import Control.Monad.Error.Class (throwError)
import Effect.Aff (Aff, Milliseconds(..), delay, forkAff, joinFiber, never)
import Effect.Aff.AVar as AVar
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Effect.Unsafe (unsafePerformEffect)
import Proof.Concurrent (EveryOrder, always, anyTime, choose, everyOrder)

lostUpdate :: EveryOrder
lostUpdate = everyOrder do
  ref <- liftEffect (Ref.new 0)
  let
    deposit n = do
      anyTime "reading"
      balance <- liftEffect (Ref.read ref)
      anyTime ("writing " <> show n)
      liftEffect (Ref.write (balance + n) ref)
  parTraverse_ deposit [ 1, 10 ]
  total <- liftEffect (Ref.read ref)
  pure (total == 11)

deadlock :: EveryOrder
deadlock = everyOrder do
  a <- AVar.new unit
  b <- AVar.new unit
  let
    both x y = do
      AVar.take x
      anyTime "working"
      AVar.take y
      AVar.put unit y
      AVar.put unit x
  one <- forkAff (both a b)
  two <- forkAff (both b a)
  joinFiber one
  joinFiber two
  pure true

-- | A chain of short timers can take longer than one long one, because timers fire
-- | late.
lateTimer :: EveryOrder
lateTimer = everyOrder do
  let short = delay (Milliseconds 10.0)
  sequential (parallel (short *> short $> true) <|> parallel (delay (Milliseconds 100.0) $> false))

brokenOnTheWay :: EveryOrder
brokenOnTheWay = everyOrder do
  ref <- liftEffect (Ref.new 0)
  always "never negative" (Ref.read ref <#> (_ >= 0))
  liftEffect (Ref.write (-1) ref)
  anyTime "waiting"
  liftEffect (Ref.write 0 ref)
  pure true

lostError :: EveryOrder
lostError = everyOrder do
  _ <- forkAff (anyTime "saving" *> throwError (error "disk full") :: Aff Unit)
  anyTime "the rest"
  anyTime "more"
  pure true

oneAnswerFails :: EveryOrder
oneAnswerFails = everyOrder do
  answer <- choose "the answer" [ 200, 404, 500 ]
  anyTime "loading"
  pure (answer < 500)

neverEnds :: EveryOrder
neverEnds = everyOrder (never :: Aff Boolean)

endlessPolling :: EveryOrder
endlessPolling = everyOrder (poll 1)
  where
  poll n = do
    delay (Milliseconds 1.0)
    poll (n + 1)

shared :: Ref Int
shared = unsafePerformEffect (Ref.new 0)

remembers :: EveryOrder
remembers = everyOrder do
  n <- liftEffect (Ref.modify (_ + 1) shared)
  parTraverse_ (\i -> anyTime ("step " <> show (n + i))) [ 1, 2 ]
  pure true
