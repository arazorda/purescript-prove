-- | Dividing the smallest Int by -1 leaves the Int range.
module Bogus.DivOverflow where

import Prelude
import Proof (Theorem, qed, theorem, (===))

divWraps :: Theorem
divWraps = theorem ((-2147483648) / (-1) === (-2147483648)) qed
