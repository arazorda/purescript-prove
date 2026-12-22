module Bogus.Ints where

import Prelude

import Proof (Theorem, holds, qed, theorem, (===))

-- | False for the largest Int.
nextIsBigger :: Int -> Theorem
nextIsBigger n = theorem (holds (n + 1 > n)) qed

-- | True for wrapping integers, but JavaScript rounds large products first.
bigProduct :: Theorem
bigProduct = theorem (2147483647 * 2147483647 === 1) qed

-- | Dividing the smallest Int by -1 leaves the Int range.
divWraps :: Theorem
divWraps = theorem ((-2147483648) / (-1) === (-2147483648)) qed
