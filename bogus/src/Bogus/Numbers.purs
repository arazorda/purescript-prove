-- | Laws that hold for real numbers, but not for JavaScript's.
module Bogus.Numbers where

import Prelude
import Data.Int (toNumber)
import Data.Maybe (Maybe(..))
import Proof (Theorem, holds, qed, theorem, (===), (==>))

sameZero :: Number -> Number -> Theorem
sameZero x y = theorem (holds (x == y) ==> (1.0 / x === 1.0 / y)) qed

-- | Prelude's definition says true, and the compiled code says false.
notSmaller :: Theorem
notSmaller = theorem (holds (0.0 / 0.0 >= 1.0)) qed

negated :: Theorem
negated = theorem (1.0 / negate 0.0 === 1.0 / 0.0) qed

-- | `0 / -5` is the zero whose reciprocal is negative.
oneZero :: Int -> Theorem
oneZero n = theorem (1.0 / toNumber (0 / n) === 1.0 / 0.0) qed

isZero :: Maybe Number -> Boolean
isZero = case _ of
  Just 0.0 -> true
  _ -> false

-- | Both zeros match the pattern.
otherZero :: Theorem
otherZero = theorem (isZero (Just (0.0 * -1.0)) === false) qed
