module Accounts.Checks where

import Prelude

import Accounts (Store, safeDeposit)
import Control.Parallel (parTraverse_)
import Effect.Aff (attempt, error, forkAff, joinFiber, killFiber, throwError)
import Effect.Aff.AVar as AVar
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, always, anyTime, choose, everyOrder)

-- | Reading and writing take a while, so others can get in between.
slowStore :: Ref Int -> Store
slowStore ref =
  { read: anyTime "reading" *> liftEffect (Ref.read ref)
  , write: \n -> anyTime ("writing " <> show n) *> liftEffect (Ref.write n ref)
  }

depositsAddUp :: EveryOrder
depositsAddUp = everyOrder do
  ref <- liftEffect (Ref.new 0)
  lock <- AVar.new unit
  always "the balance never goes down" (Ref.read ref <#> (_ >= 0))
  parTraverse_ (\n -> anyTime ("customer " <> show n <> " arriving") *> safeDeposit lock (slowStore ref) n) [ 1, 10, 100 ]
  total <- liftEffect (Ref.read ref)
  pure (total == 111)

-- | Whether it was cancelled, failed or neither, the next one gets the lock.
lockIsGivenBack :: EveryOrder
lockIsGivenBack = everyOrder do
  ref <- liftEffect (Ref.new 0)
  lock <- AVar.new unit
  fails <- choose "failing" [ true, false ]
  let
    store = slowStore ref
    unsure = store { write = \n -> if fails then throwError (error "no connection") else store.write n }
  first <- forkAff (attempt (safeDeposit lock unsure 1))
  second <- forkAff (safeDeposit lock store 10)
  anyTime "the user leaves" *> killFiber (error "cancelled") first
  joinFiber second
  total <- liftEffect (Ref.read ref)
  pure (total == 10 || total == 11)
