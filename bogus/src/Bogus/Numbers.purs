-- | Laws that hold for real numbers, but not for JavaScript's.
module Bogus.Numbers where

import Prelude
import Data.Int (toNumber)
import Proof (Theorem, holds, qed, theorem, (===), (==>))

equalsItself :: Number -> Theorem
equalsItself x = theorem (holds (x == x)) qed

associates :: Number -> Number -> Number -> Theorem
associates x y z = theorem ((x + y) + z === x + (y + z)) qed

commonSum :: Theorem
commonSum = theorem (0.1 + 0.2 === 0.3) qed

sameZero :: Number -> Number -> Theorem
sameZero x y = theorem (holds (x == y) ==> (1.0 / x === 1.0 / y)) qed

timesZero :: Number -> Theorem
timesZero x = theorem (x * 0.0 === 0.0) qed

-- | Prelude's definition says true, and the compiled code says false.
notSmaller :: Theorem
notSmaller = theorem (holds (0.0 / 0.0 >= 1.0)) qed

negated :: Theorem
negated = theorem (1.0 / negate 0.0 === 1.0 / 0.0) qed

-- | `0 / -5` is the zero whose reciprocal is negative.
oneZero :: Int -> Theorem
oneZero n = theorem (1.0 / toNumber (0 / n) === 1.0 / 0.0) qed
