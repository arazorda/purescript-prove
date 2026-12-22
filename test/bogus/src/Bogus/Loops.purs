module Bogus.Loops where

import Prelude

import Proof (Theorem, by, holds, qed, theorem, (===))

-- | Skips over 0 when it starts at an odd number.
down :: Int -> Int
down n = if n == 0 then 0 else down (n - 2)

downIsFive :: Theorem
downIsFive = theorem (down 1 === 5) qed

-- | No `Int` is bigger than all of them.
up :: Int -> Int -> Int
up end n = if n > end then 0 else up end (n + 1)

upIsZero :: Int -> Theorem
upIsZero n = theorem (up top n === 0) qed

-- | Induction that never reaches a first case.
positive :: Int -> Theorem
positive n = theorem (holds (n > 0)) (by [ positive (n - 1) ])

data Never = Never Never

-- | Never returns, so it can't be taken to return something impossible.
spin :: Int -> Never
spin n = spin (n + 1)

fromNever :: Never -> Theorem
fromNever x = theorem (1 === 2) case x of
  Never inner -> by [ fromNever inner ]

spinProvesAnything :: Theorem
spinProvesAnything = theorem (1 === 2) (by [ fromNever (spin 0) ])
