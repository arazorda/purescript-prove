-- | Nothing is known about a type from JavaScript, not even that it is empty.
module Bogus.ForeignType where

import Prelude

import Proof (Theorem, qed, theorem, (===))

foreign import data Handle :: Type

allSame :: Handle -> Handle -> Theorem
allSame a b = theorem (a === b) qed

noHandles :: Handle -> Theorem
noHandles _ = theorem (1 === 2) qed
