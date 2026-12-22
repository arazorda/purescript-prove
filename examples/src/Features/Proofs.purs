module Features.Proofs where

import Prelude

import Data.Either (Either(..))
import Data.Function.Uncurried (mkFn0, runFn0)
import Data.List (List(..), (:))
import Data.Maybe (Maybe(..))
import Features (Tree(..), barField, charDigit, classify, constantFn0, digitChar, greet, isOkStatus, largest, mirror, siblingLoops, vowel)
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

siblings :: Boolean
siblings = siblingLoops (Left 3) == 9 && siblingLoops (Right (1 : 2 : 3 : Nil)) == 6

casesFallThroughHolds :: Theorem
casesFallThroughHolds = theorem (holds casesFallThrough) qed

literalsHold :: Theorem
literalsHold = theorem (holds literals) qed

siblingsHold :: Theorem
siblingsHold = theorem (holds siblings) qed

runFn0Literal :: Theorem
runFn0Literal = theorem (runFn0 (mkFn0 \_ -> 42) === 42) qed

runFn0Constant :: Theorem
runFn0Constant = theorem (runFn0 constantFn0 === 42) qed

barFieldOpen :: forall r. { "|r" :: Int | r } -> Theorem
barFieldOpen x = theorem (barField x === x."|r") qed

barFieldClosed :: Theorem
barFieldClosed = theorem (barField { "|r": 7, extra: true } === 7) qed

mapMirror :: forall a b. (a -> b) -> Tree a -> Theorem
mapMirror f t = theorem (map f (mirror t) === mirror (map f t)) case t of
  Leaf -> qed
  Node l _ r -> by [ mapMirror f l, mapMirror f r ]

largestIsLarge :: Int -> Int -> Theorem
largestIsLarge a b = theorem (holds (largest a b >= a && largest a b >= b)) qed

-- | A proof can split on any expression.
halvesAreSmaller :: Int -> Theorem
halvesAreSmaller n = theorem (holds (n > 0) ==> holds (n / 2 < n)) case n > 0 of
  true -> qed
  false -> qed

-- | Small bounded `Int` and `Char` ranges and finite disjunctions split automatically.
charDigitRoundTrip :: Int -> Theorem
charDigitRoundTrip d = theorem (holds (d >= 0 && d < 10) ==> (charDigit (digitChar d) === Just d)) qed

digitCharRoundTrip :: Char -> Theorem
digitCharRoundTrip c = theorem
  (holds ('0' <= c && c <= '9') ==> (map digitChar (charDigit c) === Just c))
  qed

okStatuses :: Int -> Theorem
okStatuses code = theorem
  (holds (code == 200 || code == 201 || code == 204) ==> holds (isOkStatus code))
  qed

boundedSquare :: Int -> Theorem
boundedSquare d = theorem (holds (d >= -3 && d <= 3) ==> holds (d * d < 10)) qed
