module Bogus.Review where

import Prelude
import Data.Int (toNumber)
import Proof (Theorem, theorem, holds, qed, (===), (==>))

over :: Int
over = (-2147483648) / (-1)

inRange :: Boolean
inRange = over <= 2147483647

overflowProof :: Theorem
overflowProof = theorem (holds inRange) qed

normal :: Int -> Boolean
normal x = x + 0 == x

plusZero :: Theorem
plusZero = theorem (holds (normal over)) qed

inverse :: Int -> Number
inverse x = 1.0 / toNumber x

zero :: Int -> Theorem
zero n = theorem (holds (n == 0) ==> (inverse n === inverse 0)) qed

zero2 :: Int -> Theorem
zero2 n = theorem (inverse (n + 0) === inverse n) qed

-- Structural equality sees the sign of zero even before conversion.
signedZero :: Theorem
signedZero = theorem (0 / (-5) === 0) qed

ordinary :: Int -> Theorem
ordinary n = theorem (n + 0 === n) qed

-- Positive controls cover symbolic inputs and the sign-insensitive literal pattern.
divideByOne :: Int -> Theorem
divideByOne x = theorem (toNumber (x / 1) === toNumber x) qed

matchesZero :: Int -> Boolean
matchesZero 0 = true
matchesZero _ = false

negativeZeroPattern :: Theorem
negativeZeroPattern = theorem (holds (matchesZero (0 / (-1)))) qed

type Alias = Theorem

missed :: Alias
missed = theorem (holds false) qed
