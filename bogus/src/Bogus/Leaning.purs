-- | True by itself, but its proof uses a false theorem.
module Bogus.Leaning where

import Prelude
import Proof (Theorem, by, qed, theorem, (===))

wrong :: Int -> Theorem
wrong n = theorem (n === 0) qed

leaning :: Int -> Theorem
leaning n = theorem (n + 1 === 1) (by [ wrong n ])
