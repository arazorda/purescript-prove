-- | Nothing is known about a type from JavaScript, not even that it is empty.
module Bogus.ForeignType where

import Prelude
import Proof (Theorem, qed, theorem, (===))

foreign import data Handle :: Type

foreign import data Box :: Type -> Type

allSame :: Handle -> Handle -> Theorem
allSame a b = theorem (a === b) qed

noHandles :: Handle -> Theorem
noHandles _ = theorem (1 === 2) qed

noBoxes :: Box Int -> Theorem
noBoxes _ = theorem (1 === 2) qed
