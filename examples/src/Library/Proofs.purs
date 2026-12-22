module Library.Proofs where

import Prelude

import Control.Monad.State (execState)
import Data.Array as Array
import Data.Foldable (foldl)
import Data.List (List(..), (:))
import Data.List as List
import Data.Maybe (Maybe(..))
import Library (addTwo, lengthOf, total)
import Proof (Theorem, by, holds, qed, theorem, (===))

countFrom :: forall a. Int -> List a -> Theorem
countFrom n xs = theorem (foldl (\acc _ -> acc + 1) n xs === n + lengthOf xs) case xs of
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
