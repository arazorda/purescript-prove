module Programs.Proofs where

import Prelude

import Effect (Effect, forE, foreachE)
import Programs (announce, announceTwice, safeChecksum, twice)
import Proof (Theorem, holds, qed, theorem, (===))

announcesTwice :: String -> Theorem
announcesTwice message = theorem (announceTwice message === twice (announce message)) qed

-- | Whatever the foreign function does.
checksumIsSafe :: String -> Theorem
checksumIsSafe s = theorem (holds (safeChecksum s >= 0)) qed

associative :: forall a b c. Effect a -> (a -> Effect b) -> (b -> Effect c) -> Theorem
associative m f g = theorem ((m >>= f >>= g) === (m >>= \a -> f a >>= g)) qed

countsFromLow :: (Int -> Effect Unit) -> Theorem
countsFromLow f = theorem (forE 3 6 f === (f 3 *> f 4 *> f 5)) qed

visitsEach :: forall a. a -> a -> (a -> Effect Unit) -> Theorem
visitsEach x y f = theorem (foreachE [ x, y ] f === (f x *> f y)) qed
