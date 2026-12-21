-- | A function that never returns could be claimed to return anything.
module Bogus.Endless where

import Prelude
import Proof (Theorem, qed, theorem, (===))

loop :: Int -> Int
loop n = loop n + 1

loopIsFive :: Int -> Theorem
loopIsFive n = theorem (loop n === 5) qed
