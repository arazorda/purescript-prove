module Library.Proofs where

import Prelude

import Control.Monad.State (execState)
import Data.Array as Array
import Data.Foldable (foldl)
import Data.List (List(..), (:))
import Data.List as List
import Data.Maybe (Maybe(..))
import Library (addTwo, lengthOf, total)
import Proof (Theorem, by, claim, holds, qed, theorem, (===))

countFrom :: forall a. Int -> List a -> Theorem
countFrom n xs = theorem (foldl (\acc _ -> acc + 1) (n + 0) xs === n + lengthOf xs) case xs of
  Nil -> qed
  _ : rest -> by [ countFrom (n + 1) rest, countFrom 1 rest ]

lengthCons :: forall a. a -> List a -> Theorem
lengthCons x xs = theorem (lengthOf (x : xs) === 1 + lengthOf xs) (by [ countFrom 1 xs ])

totalAppend :: Array Int -> Array Int -> Theorem
totalAppend xs ys = theorem (total (xs <> ys) === total xs + total ys) case Array.uncons xs of
  Nothing -> qed
  Just { tail } -> by [ totalAppend tail ys ]

lists :: Boolean
lists = List.sort (3 : 1 : 2 : Nil) == (1 : 2 : 3 : Nil)
  && List.nub (1 : 2 : 1 : Nil) == (1 : 2 : Nil)
  && List.range 1 3 == (1 : 2 : 3 : Nil)
  && List.range 1 (-1) == (1 : 0 : -1 : Nil)

listsHold :: Theorem
listsHold = theorem (holds lists) qed

addsTwo :: Int -> Theorem
addsTwo n = theorem (execState addTwo n === n + 2) qed

-- | Multi-step proof using chained `claim` steps.
totalAppendPair :: Array Int -> Int -> Int -> Theorem
totalAppendPair xs a b = theorem (total (xs <> [ a, b ]) === total xs + a + b)
  ( claim (total (xs <> [ a, b ]) === total xs + total [ a, b ])
      (by [ totalAppend xs [ a, b ] ])
      ( claim (total [ a, b ] === a + b)
          qed
          qed
      )
  )

-- | Nested `claim` inside the justification of another `claim`.
totalSnoc :: Array Int -> Int -> Theorem
totalSnoc xs a = theorem (total (Array.snoc xs a) === total xs + a)
  ( claim (total (xs <> [ a ]) === total xs + a)
      ( claim (total (xs <> [ a ]) === total xs + total [ a ])
          (by [ totalAppend xs [ a ] ])
          qed
      )
      qed
  )

-- | `claim` steps inside `case` arms with unique generated hypothesis names.
listMapFilterLength :: forall a b. (a -> b) -> (a -> Boolean) -> List a -> Theorem
listMapFilterLength f p xs = theorem (lengthOf (map f (List.filter p xs)) === lengthOf (List.filter p xs)) case xs of
  Nil ->
    claim (List.filter p Nil === Nil)
      qed
      qed
  x : rest ->
    claim (lengthOf (map f (List.filter p rest)) === lengthOf (List.filter p rest))
      (by [ listMapFilterLength f p rest ])
      ( claim (lengthOf (map f (x : List.filter p rest)) === 1 + lengthOf (List.filter p rest))
          (by [ lengthCons (f x) (map f (List.filter p rest)) ])
          qed
      )
