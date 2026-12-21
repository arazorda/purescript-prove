module Bogus.Strings where

import Prelude

import Data.String (Pattern(..), Replacement(..))
import Data.String as String
import Data.String.CodeUnits as Units
import Proof (Theorem, holds, qed, theorem, (===))

-- | `$&` puts the match back.
dollar :: Theorem
dollar = theorem (String.replace (Pattern "a") (Replacement "$&b") "a" === "$&b") qed

-- | 😀 is one character in two code units.
sameLength :: String -> Theorem
sameLength s = theorem (String.length s === Units.length s) qed

-- | Joining with something the parts contain can't be undone.
splitUndoes :: Array String -> Theorem
splitUndoes parts = theorem (String.split (Pattern ",") (String.joinWith "," parts) === parts) qed

upperTwice :: String -> Theorem
upperTwice s = theorem (String.toUpper s === s) qed

contains :: String -> String -> Theorem
contains a b = theorem (holds (String.contains (Pattern a) b)) qed
