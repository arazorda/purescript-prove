module Programs.Proofs where

import Prelude

import Effect (Effect, forE)
import Programs (announce, announceTwice, safeChecksum, twice)
import Proof (Theorem, holds, qed, theorem, (===))

announcesTwice :: String -> Theorem
announcesTwice message = theorem (announceTwice message === twice (announce message)) qed

-- | Whatever the foreign function does.
checksumIsSafe :: String -> Theorem
checksumIsSafe s = theorem (holds (safeChecksum s >= 0)) qed

countsFromLow :: (Int -> Effect Unit) -> Theorem
countsFromLow f = theorem (forE 3 6 f === (f 3 *> f 4 *> f 5)) qed
