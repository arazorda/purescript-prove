-- | Nothing makes an instance obey the laws of its class.
module Bogus.Lawless where

import Prelude
import Data.Array (reverse, sort)
import Partial.Unsafe (unsafePartial)
import Proof (Theorem, claim, holds, qed, theorem, (===))

data Odd = Odd

instance Eq Odd where
  eq _ _ = false

reflexive :: forall a. Eq a => a -> Theorem
reflexive a = theorem (holds (a == a)) qed

oddReflexive :: Odd -> Theorem
oddReflexive a = theorem (holds (a == a)) qed

sortedTheSame :: forall a. Ord a => Array a -> Theorem
sortedTheSame xs = theorem (sort (reverse xs) === sort xs) qed

badBool :: Boolean -> Int
badBool b = unsafePartial case b of
  true -> 1
  true -> 2

badBoolFalse :: Theorem
badBoolFalse = theorem (badBool false === 2) qed

falseClaim :: Int -> Theorem
falseClaim n = theorem (n === n)
  (claim (n === n + 1) qed qed)
