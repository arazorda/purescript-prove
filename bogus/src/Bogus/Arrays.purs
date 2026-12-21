module Bogus.Arrays where

import Prelude

import Data.Array as Array
import Data.Maybe (Maybe(..))
import Proof (Theorem, qed, theorem, (===))

reversed :: forall a. Array a -> Theorem
reversed xs = theorem (Array.reverse xs === xs) qed

neverEmpty :: forall a. Array a -> a -> Theorem
neverEmpty xs x = theorem (Array.head xs === Just x) qed

-- | A range can go down.
emptyRange :: Theorem
emptyRange = theorem (Array.range 1 0 === []) qed
