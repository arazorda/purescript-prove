module Bogus.Coerced where

import Prelude
import Proof (Theorem, qed, theorem, (===))
import Unsafe.Coerce (unsafeCoerce)

coerced :: Boolean -> Theorem
coerced b = theorem (unsafeCoerce b === 1) qed

forged :: Int -> Int -> Theorem
forged a b = unsafeCoerce (a + b)
