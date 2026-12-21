module Loops.Proofs where

import Prelude

import Data.List (List(..), (:))
import Loops (countUp, digits, evens, reverse, sum, sumTo, tag)
import Proof (Theorem, by, holds, qed, theorem, (===), (==>))

-- | A copy of the loop inside `reverse`, so that proofs can talk about it.
onto :: forall a. List a -> List a -> List a
onto done Nil = done
onto done (x : xs) = onto (x : done) xs

reverseIsOnto :: forall a. List a -> Theorem
reverseIsOnto xs = theorem (reverse xs === onto Nil xs) qed

ontoAppends :: forall a. List a -> List a -> List a -> Theorem
ontoAppends done more xs = theorem (onto (append' done more) xs === append' (onto done xs) more) case xs of
  Nil -> qed
  x : rest -> by [ ontoAppends (x : done) more rest ]

append' :: forall a. List a -> List a -> List a
append' Nil ys = ys
append' (x : xs) ys = x : append' xs ys

reverseCons :: forall a. a -> List a -> Theorem
reverseCons x xs = theorem (reverse (x : xs) === append' (reverse xs) (x : Nil))
  (by [ reverseIsOnto (x : xs), reverseIsOnto xs, ontoAppends Nil (x : Nil) xs ])

sumSingle :: Int -> Theorem
sumSingle x = theorem (sum (x : Nil) === x) qed

sumToStep :: Int -> Theorem
sumToStep n = theorem (holds (n > 0) ==> (sumTo n === n + sumTo (n - 1))) qed

-- | Induction on an `Int`.
evensIsIdentity :: Int -> Theorem
evensIsIdentity n = theorem (evens n === n) case n == 0 of
  true -> qed
  false -> by [ evensIsIdentity (n - 1) ]

countUpEmpty :: Int -> Theorem
countUpEmpty n = theorem (holds (n <= 0) ==> (countUp n === Nil)) qed

digitsPositive :: Int -> Theorem
digitsPositive n = theorem (holds (n < 100) ==> holds (digits n <= 2)) qed

tagIsOdd :: Int -> Theorem
tagIsOdd n = theorem (holds (n == 3) ==> (tag n === 7)) qed

loops :: Boolean
loops = sum (1 : 2 : 3 : Nil) == 6 && sumTo 4 == 10 && digits 1234 == 4 && countUp 3 == (0 : 1 : 2 : Nil)

loopsHold :: Theorem
loopsHold = theorem (holds loops) qed
