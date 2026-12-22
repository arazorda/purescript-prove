-- | A type whose constructors are hidden is not an empty type.
module Bogus.Hidden (Hidden, make, hiddenIsEmpty) where

import Prelude
import Proof (Theorem, qed, theorem, (===))

data Hidden = A | B

make :: Boolean -> Hidden
make b = if b then A else B

hiddenIsEmpty :: Hidden -> Hidden -> Theorem
hiddenIsEmpty a b = theorem (a === b) qed
