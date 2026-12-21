-- | Loops, as local functions and as recursion on an `Int`.
module Loops (sum, reverse, sumTo, countUp, digits, evens, tag) where

import Prelude

import Data.List (List(..), (:))

sum :: List Int -> Int
sum = go 0
  where
  go total Nil = total
  go total (x : xs) = go (total + x) xs

reverse :: forall a. List a -> List a
reverse = go Nil
  where
  go done Nil = done
  go done (x : xs) = go (x : done) xs

sumTo :: Int -> Int
sumTo n
  | n <= 0 = 0
  | otherwise = n + sumTo (n - 1)

countUp :: Int -> List Int
countUp end = go 0
  where
  go i
    | i >= end = Nil
    | otherwise = i : go (i + 1)

digits :: Int -> Int
digits n = if n < 10 then 1 else 1 + digits (n / 10)

evens :: Int -> Int
evens = halve
  where
  halve n = case n of
    0 -> 0
    _ -> 1 + halve (n - 1)

tag :: Int -> Int
tag n = hidden n + 1

hidden :: Int -> Int
hidden n = n * 2
