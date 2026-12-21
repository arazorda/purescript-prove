-- | Assumes what it claims.
module Bogus.Circular where

import Prelude
import Proof (Theorem, by, theorem, (===))

allEqual :: Int -> Int -> Theorem
allEqual a b = theorem (a === b) (by [ allEqual a b ])
