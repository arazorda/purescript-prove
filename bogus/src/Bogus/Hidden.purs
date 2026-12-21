-- | A type whose constructors are hidden is not an empty type.
module Bogus.Hidden (Hidden, HiddenNewtype, make, makeNewtype, hiddenIsEmpty, hiddenNewtypeIsEmpty) where

import Prelude
import Proof (Theorem, qed, theorem, (===))

data Hidden = A | B

newtype HiddenNewtype = C Int

make :: Boolean -> Hidden
make b = if b then A else B

makeNewtype :: Int -> HiddenNewtype
makeNewtype = C

hiddenIsEmpty :: Hidden -> Hidden -> Theorem
hiddenIsEmpty a b = theorem (a === b) qed

hiddenNewtypeIsEmpty :: HiddenNewtype -> HiddenNewtype -> Theorem
hiddenNewtypeIsEmpty a b = theorem (a === b) qed
