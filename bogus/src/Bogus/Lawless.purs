-- | Nothing makes an instance obey the laws of its class.
module Bogus.Lawless where

import Prelude
import Proof (Theorem, holds, qed, theorem)

data Odd = Odd

instance Eq Odd where
  eq _ _ = false

reflexive :: forall a. Eq a => a -> Theorem
reflexive a = theorem (holds (a == a)) qed

oddReflexive :: Odd -> Theorem
oddReflexive a = theorem (holds (a == a)) qed
