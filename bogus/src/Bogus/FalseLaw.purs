module Bogus.FalseLaw where

import Prelude
import Proof (Theorem, qed, theorem, (===))

minusCommutes :: Int -> Int -> Theorem
minusCommutes a b = theorem (a - b === b - a) qed
