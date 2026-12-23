module Bogus.Hygiene where

import Prelude
import Proof (Theorem, theorem, holds, qed, (===))

first :: Int -> Int -> Int
first arg'0 = const arg'0

value :: Boolean
value = first 1 2 == 2

wrong :: Theorem
wrong = theorem (holds value) qed

wrongGeneral :: Int -> Int -> Theorem
wrongGeneral a b = theorem (first a b === b) qed

right :: Int -> Int -> Theorem
right a b = theorem (first a b === a) qed
