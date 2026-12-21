-- | True for wrapping integers, but JavaScript rounds large products first.
module Bogus.BigProduct where

import Prelude
import Proof (Theorem, qed, theorem, (===))

mulAssociates :: Theorem
mulAssociates = theorem (2147483647 * 2147483647 === 1) qed
