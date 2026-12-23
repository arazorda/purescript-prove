module Bogus.ArrayBounds where

import Prelude

import Data.Array as Array
import Data.Maybe (Maybe(..))
import Proof (Theorem, holds, qed, theorem, (===))

-- A length is always nonnegative but may exceed the signed maximum.
nonNegative :: forall a. Array a -> Theorem
nonNegative xs = theorem (holds (Array.length xs >= 0)) qed

signedLength :: forall a. Array a -> Theorem
signedLength xs = theorem (holds (Array.length xs <= top)) qed

-- Adding zero coerces the raw length to a signed word.
normalized :: forall a. Array a -> Theorem
normalized xs = theorem (Array.length xs + 0 === Array.length xs) qed

appendLength :: forall a. Array a -> Array a -> Theorem
appendLength xs ys = theorem (Array.length (xs <> ys) === Array.length xs + Array.length ys) qed

-- When the appended element has index 2^31, last uses a negative index.
lastSnoc :: forall a. Array a -> a -> Theorem
lastSnoc xs x = theorem (Array.last (Array.snoc xs x) === Just x) qed

unsnocSnoc :: forall a. Array a -> a -> Theorem
unsnocSnoc xs x = theorem (Array.unsnoc (Array.snoc xs x) === Just { init: xs, last: x }) qed
