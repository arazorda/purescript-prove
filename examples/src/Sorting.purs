-- | Recursion on what another function returns.
module Sorting where

import Prelude

import Data.Array as Array
import Data.List (List(..), (:))
import Data.Maybe (Maybe(..))

merge :: List Int -> List Int -> List Int
merge xs@(x : xs') ys@(y : ys')
  | x <= y = x : merge xs' ys
  | otherwise = y : merge xs ys'
merge Nil ys = ys
merge xs Nil = xs

without :: Int -> List Int -> List Int
without _ Nil = Nil
without n (x : xs) = if x == n then without n xs else x : without n xs

unique :: List Int -> List Int
unique Nil = Nil
unique (x : xs) = x : unique (without x xs)

quicksort :: Array Int -> Array Int
quicksort xs = case Array.uncons xs of
  Nothing -> []
  Just { head, tail } -> quicksort (Array.filter (_ < head) tail) <> [ head ] <> quicksort (Array.filter (_ >= head) tail)

-- | Halves even numbers and steps up from odd ones. Nobody knows if it always ends.
collatz :: Int -> Int -> Int
collatz steps n
  | n == 1 = steps
  | n `mod` 2 == 0 = collatz (steps + 1) (n / 2)
  | otherwise = collatz (steps + 1) (3 * n + 1)
