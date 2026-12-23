module Bogus.Ints where

import Prelude

import Data.Maybe (Maybe(..))
import Proof (Theorem, holds, qed, theorem, (===), (==>))

-- | False for the largest Int.
nextIsBigger :: Int -> Theorem
nextIsBigger n = theorem (holds (n + 1 > n)) qed

-- | True for wrapping integers, but JavaScript rounds large products first.
bigProduct :: Theorem
bigProduct = theorem (2147483647 * 2147483647 === 1) qed

-- | Dividing the smallest Int by -1 leaves the Int range.
divWraps :: Theorem
divWraps = theorem ((-2147483648) / (-1) === (-2147483648)) qed

-- | False at d = 9: bounded splitting must reject off-by-one claims.
boundedOffByOne :: Int -> Theorem
boundedOffByOne d = theorem (holds (d >= 0 && d < 10) ==> holds (d < 9)) qed

-- | False at code = 500: finite disjunction splitting must check every branch.
statusDisjunctionBogus :: Int -> Theorem
statusDisjunctionBogus code = theorem
  (holds (code == 200 || code == 201 || code == 500) ==> holds (code < 300))
  qed

-- | False at c = '9': bounded Char splitting must reject off-by-one claims.
charRangeOffByOne :: Char -> Theorem
charRangeOffByOne c = theorem (holds ('0' <= c && c <= '9') ==> holds (c < '9')) qed

-- | False at x = 1: guarded Maybe simplification must not over-approximate bounds.
smartCtorBogus :: Int -> Int -> Theorem
smartCtorBogus x y = theorem
  ((if x >= 1 && x <= 100 then Just (x * 10 - 1) else Nothing) === Just y ==> holds (y >= 10))
  qed
