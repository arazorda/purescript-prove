-- | Random values that are the same for each seed.
module Test.Random (Random, below, chance, newRandom, oneOf) where

import Prelude

import Data.Array (length)
import Data.Function (applyN)
import Effect (Effect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Machine.Forever (at)
import Random.LCG (Seed, lcgNext, mkSeed, unSeed)

type Random = Ref Seed

newRandom :: Int -> Effect Random
newRandom seed = Ref.new (applyN lcgNext 5 (mkSeed seed))

below :: Random -> Int -> Effect Int
below random n = (_ `mod` n) <<< unSeed <$> Ref.modify lcgNext random

oneOf :: forall a. Random -> Array a -> Effect a
oneOf random xs = at xs <$> below random (length xs)

-- | True so many times of a hundred.
chance :: Random -> Int -> Effect Boolean
chance random percent = (_ < percent) <$> below random 100
