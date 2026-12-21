-- | Two false theorems that lean on each other.
module Bogus.CircularPair where

import Prelude
import Proof (Theorem, by, theorem, (===))

first :: Int -> Int -> Theorem
first a b = theorem (a === b) (by [ second a b ])

second :: Int -> Int -> Theorem
second a b = theorem (a === b) (by [ first a b ])
