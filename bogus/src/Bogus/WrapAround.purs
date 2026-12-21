-- | False for the largest Int.
module Bogus.WrapAround where

import Prelude
import Proof (Theorem, holds, qed, theorem)

nextIsBigger :: Int -> Theorem
nextIsBigger n = theorem (holds (n + 1 > n)) qed
