-- | A foreign function can claim to return something that doesn't exist.
module Bogus.Conjured where

import Prelude
import Proof (Theorem, by, theorem, (===))

data Never = Never Never

foreign import conjured :: Never

foreign import anything :: forall a. a

foreign import dangerous :: Int -> Never

-- | True, because there is no such value.
vacuous :: Never -> Theorem
vacuous x = theorem (1 === 2) case x of
  Never inner -> by [ vacuous inner ]

oneIsTwo :: Theorem
oneIsTwo = theorem (1 === 2) (by [ vacuous conjured ])

stillTwo :: Theorem
stillTwo = theorem (1 === 2) (by [ vacuous anything ])

yetTwo :: Theorem
yetTwo = theorem (1 === 2) (by [ vacuous (dangerous 3) ])
