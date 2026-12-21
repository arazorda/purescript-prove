module Bogus.Loops where

import Prelude

import Data.List (List(..), (:))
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

reverse :: forall a. List a -> List a
reverse = go Nil
  where
  go done Nil = done
  go done (x : xs) = go (x : done) xs

reverseIsIdentity :: forall a. List a -> Theorem
reverseIsIdentity xs = theorem (reverse xs === xs) qed

forever :: Int -> Int
forever = go
  where
  go n = go (n + 1) + 1

foreverIsFive :: Theorem
foreverIsFive = theorem (forever 0 === 5) qed

-- | Induction that never reaches a first case.
positive :: Int -> Theorem
positive n = theorem (holds (n > 0)) (by [ positive (n - 1) ])
