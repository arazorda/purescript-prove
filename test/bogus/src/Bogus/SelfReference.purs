-- | A type that contains functions from itself can loop without recursion.
module Bogus.SelfReference where

import Prelude
import Proof (Theorem, by, qed, theorem, (===))

newtype Self = Self (Self -> Int)

apply' :: Self -> Int
apply' self@(Self f) = f self

endless :: Int
endless = apply' (Self (\self -> apply' self + 1))

endlessIsFive :: Theorem
endlessIsFive = theorem (endless === 5) qed

data Bad = Bad (Unit -> Bad)

fromBad :: Bad -> Theorem
fromBad b = theorem (false === true) case b of
  Bad f -> by [ fromBad (f unit) ]
