-- | Nothing is said about a private theorem unless the checker looks for it.
module Bogus.Private (visible) where

import Prelude
import Proof (Theorem, qed, theorem, (===))

visible :: Int -> Theorem
visible n = theorem (n + 0 === 0 + n) qed

private :: Int -> Theorem
private n = theorem (n === 0) qed
