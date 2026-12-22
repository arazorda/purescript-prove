module Sorting.Proofs where

import Prelude

import Data.List (List(..), (:))
import Proof (Theorem, by, holds, qed, theorem, (===), (==>))
import Sorting (collatz, merge, quicksort, unique)

ascending :: List Int -> Boolean
ascending (x : y : rest) = x <= y && ascending (y : rest)
ascending _ = true

mergeSorts :: List Int -> List Int -> Theorem
mergeSorts xs ys = theorem (holds (ascending xs && ascending ys) ==> holds (ascending (merge xs ys))) case xs, ys of
  _ : xs', _ : ys' -> by [ mergeSorts xs' ys, mergeSorts xs ys' ]
  Nil, _ -> qed
  _, Nil -> qed

sorting :: Boolean
sorting = quicksort [ 3, 1, 2 ] == [ 1, 2, 3 ]
  && unique (1 : 2 : 1 : Nil) == (1 : 2 : Nil)
  && collatz 0 6 == 8

sortingHolds :: Theorem
sortingHolds = theorem (holds sorting) qed

collatzHalves :: Int -> Theorem
collatzHalves steps = theorem (collatz steps 8 === collatz (steps + 1) 4) qed
