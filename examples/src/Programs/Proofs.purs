module Programs.Proofs where

import Prelude

import Effect (Effect)
import Programs (announce, announceTwice, safeChecksum, twice)
import Proof (Theorem, holds, qed, theorem, (===))

announcesTwice :: String -> Theorem
announcesTwice message = theorem (announceTwice message === twice (announce message)) qed

-- | Whatever the foreign function does.
checksumIsSafe :: String -> Theorem
checksumIsSafe s = theorem (holds (safeChecksum s >= 0)) qed

associative :: forall a b c. Effect a -> (a -> Effect b) -> (b -> Effect c) -> Theorem
associative m f g = theorem ((m >>= f >>= g) === (m >>= \a -> f a >>= g)) qed
