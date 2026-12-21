-- | A balance in a store that takes time to answer, and that others use too.
module Accounts where

import Prelude

import Effect.Aff (Aff, bracket)
import Effect.Aff.AVar (AVar)
import Effect.Aff.AVar as AVar

type Store =
  { read :: Aff Int
  , write :: Int -> Aff Unit
  }

-- | Only safe if nobody else writes in between. `Bogus.Races` shows how it goes wrong.
deposit :: Store -> Int -> Aff Unit
deposit store amount = do
  balance <- store.read
  store.write (balance + amount)

-- | One after the other, by taking the lock first.
safeDeposit :: AVar Unit -> Store -> Int -> Aff Unit
safeDeposit lock store amount =
  bracket (AVar.take lock) (\_ -> AVar.put unit lock) \_ -> deposit store amount
