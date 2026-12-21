module Features.Proofs where

import Prelude

import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Features (Nat(..), Point, Tree(..), both, classify, describe, double, flipPoint, greet, isEven, isJust', largest, mirror, orZero, vowel)
import Proof (Theorem, by, holds, qed, theorem, (===), (==>))

-- The tests also run these in JavaScript, so that a mistake in the translation
-- can't go unnoticed.

casesFallThrough :: Boolean
casesFallThrough =
  classify (Just 101) true == "big"
    && classify (Just 7) true == "lucky"
    && classify (Just (-1)) true == "NEGATIVE"
    && classify (Just (-1)) false == "negative"
    && classify Nothing true == "NOTHING"
    && classify Nothing false == "plain"
    && classify (Just 0) true == "plain"

literals :: Boolean
literals = vowel 'e' && not (vowel 'z') && greet "" == "hello" && greet "é𝄞" == "hello é𝄞"

arithmetic :: Boolean
arithmetic =
  2147483647 + 1 == (-2147483647) - 1
    && 65536 * 65536 == 0
    && (-7) / 2 == (-4)
    && (-7) `mod` 2 == 1
    && 7 / (-2) == (-3)
    && 7 / 0 == 0
    && 7 `mod` 0 == 0

libraries :: Boolean
libraries = describe (Right (Tuple 3 4)) == 14 && describe (Left "no") == 0 && orZero Nothing == 0 && isJust' (Just 1)

casesFallThroughHolds :: Theorem
casesFallThroughHolds = theorem (holds casesFallThrough) qed

literalsHold :: Theorem
literalsHold = theorem (holds literals) qed

arithmeticHolds :: Theorem
arithmeticHolds = theorem (holds arithmetic) qed

librariesHold :: Theorem
librariesHold = theorem (holds libraries) qed

doubleIsEven :: Nat -> Theorem
doubleIsEven n = theorem (holds (isEven (double n))) case n of
  Z -> qed
  S m -> by [ doubleIsEven m ]

mapIdentity :: forall a. Tree a -> Theorem
mapIdentity t = theorem (map (\x -> x) t === t) case t of
  Leaf -> qed
  Node l _ r -> by [ mapIdentity l, mapIdentity r ]

mapMirror :: forall a b. (a -> b) -> Tree a -> Theorem
mapMirror f t = theorem (map f (mirror t) === mirror (map f t)) case t of
  Leaf -> qed
  Node l _ r -> by [ mapMirror f l, mapMirror f r ]

flipTwice :: Point -> Theorem
flipTwice p = theorem (flipPoint (flipPoint p) === p) qed

largestIsLarge :: Int -> Int -> Theorem
largestIsLarge a b = theorem (holds (largest a b >= a && largest a b >= b)) qed

swapTwice :: forall a b. Tuple a b -> Theorem
swapTwice p = theorem (both (both p) === p) case p of
  Tuple _ _ -> qed

-- | A proof can split on any expression.
halvesAreSmaller :: Int -> Theorem
halvesAreSmaller n = theorem (holds (n > 0) ==> holds (n / 2 < n)) case n > 0 of
  true -> qed
  false -> qed

lastDigit :: Int -> Theorem
lastDigit n = theorem (holds (n `mod` 10 >= 0 && n `mod` 10 <= 9)) qed
