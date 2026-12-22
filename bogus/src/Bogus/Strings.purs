module Bogus.Strings where

import Prelude

import Data.String (Pattern(..), Replacement(..))
import Data.String as String
import Proof (Theorem, qed, theorem, (===))

-- | `$&` puts the match back.
dollar :: Theorem
dollar = theorem (String.replace (Pattern "a") (Replacement "$&b") "a" === "$&b") qed

upperTwice :: String -> Theorem
upperTwice s = theorem (String.toUpper s === s) qed
