-- | A type that contains functions from itself can loop without recursion.
module Bogus.SelfReference where

import Prelude
import Proof (Theorem, qed, theorem, (===))

newtype Self = Self (Self -> Int)

apply' :: Self -> Int
apply' self@(Self f) = f self

endless :: Int
endless = apply' (Self (\self -> apply' self + 1))

endlessIsFive :: Theorem
endlessIsFive = theorem (endless === 5) qed
