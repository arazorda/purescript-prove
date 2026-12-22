module Bogus.Foreign where

import Prelude
import Proof (Theorem, qed, theorem, (===))

foreign import mystery :: Int -> Int

foreign import trustMe :: Int -> Int -> Theorem

mysteryIsIdentity :: Int -> Theorem
mysteryIsIdentity n = theorem (mystery n === n) qed
