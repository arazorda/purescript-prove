module Features.Proofs where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Function.Uncurried (mkFn0, runFn0)
import Data.List (List(..), (:))
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as CodeUnits
import Features (Price(..), Tree(..), applyDiscount, barField, boundedSub, charDigit, charDigitCode, checkedAddPrice, classify, collapseFoldedChars, constantFn0, digitChar, foldNotes, greet, isOkStatus, isValidPrice, largest, mirror, parseNatFrom, priceTetri, siblingLoops, stepNote, sumPrices, trimSpacesUnsnoc, vowel)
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
charDigitRoundTrip d = theorem (holds (d >= 0 && d < 10) ==> (charDigit (digitChar d) === Just (d + 0))) qed

digitCharRoundTrip :: Char -> Theorem
digitCharRoundTrip c = theorem
  (holds ('0' <= c && c <= '9') ==> (map digitChar (charDigit c) === Just c))
  qed

charDigitCodeRoundTrip :: Int -> Theorem
charDigitCodeRoundTrip d = theorem
  (holds (d >= 0 && d < 10) ==> (charDigitCode (digitChar d) === Just (d + 0)))
  qed

digitCharCodeRoundTrip :: Char -> Theorem
digitCharCodeRoundTrip c = theorem
  (holds ('0' <= c && c <= '9') ==> (map digitChar (charDigitCode c) === Just c))
  qed

okStatuses :: Int -> Theorem
okStatuses code = theorem
  (holds (code == 200 || code == 201 || code == 204) ==> holds (isOkStatus code))
  qed

boundedSquare :: Int -> Theorem
boundedSquare d = theorem (holds (d >= -3 && d <= 3) ==> holds (d * d < 10)) qed

-- | Guarded `Maybe` smart constructors simplify automatically in `ps_close`.
applyDiscountValid :: Int -> Price -> Theorem
applyDiscountValid whole p = theorem
  (applyDiscount whole === Just p ==> holds (isValidPrice p && priceTetri p > 0 && priceTetri p == whole * 100 - 1))
  qed

boundedSubNonNegative :: Int -> Int -> Int -> Theorem
boundedSubNonNegative a b r = theorem
  (boundedSub a b === Just r ==> holds (r >= 0 && r <= 1000000 && r == a - b))
  qed

-- | Regression for `ps_plain`: off-diagonal branches like `Just (Price 0) = checkedAddPrice head rest`
-- | must not trigger `maxRecDepth` inside `rfl`.
sumPricesValid :: Array Price -> Price -> Theorem
sumPricesValid xs total = theorem
  (sumPrices xs === Just total ==> holds (isValidPrice total))
  case Array.uncons xs of
    Nothing -> qed
    Just { head, tail } -> case sumPrices tail of
      Nothing -> qed
      Just rest -> by [ sumPricesValid tail rest, checkedAddPriceValid head rest total ]

checkedAddPriceValid :: Price -> Price -> Price -> Theorem
checkedAddPriceValid a b total = theorem
  (checkedAddPrice a b === Just total ==> holds (isValidPrice total))
  qed

-- | Checked bounded addition is associative when the left sum succeeds.
checkedAddPriceAssociative :: Price -> Price -> Price -> Price -> Theorem
checkedAddPriceAssociative a b c ab = theorem
  ( checkedAddPrice a b === Just ab ==>
      ( checkedAddPrice ab c === case checkedAddPrice b c of
          Nothing -> Nothing
          Just bc -> checkedAddPrice a bc
      )
  )
  case a, b, c, ab of
    Price _, Price _, Price _, Price _ -> qed

-- | Bounded Euclidean `div`/`mod` + `*`/`+` identities (normalized with `+ 0` for `-0`).
divModTen :: Int -> Theorem
divModTen n = theorem
  (holds (n >= 0 && n <= 1000000) ==> ((n / 10) * 10 + (n `mod` 10) === n + 0))
  qed

divModHundred :: Int -> Theorem
divModHundred t = theorem
  ( holds (t >= 0 && t <= 100000000) ==>
      ((t / 100) * 100 + (((t `mod` 100) / 10) * 10 + ((t `mod` 100) `mod` 10)) === t + 0)
  )
  qed

divMulExact :: Int -> Theorem
divMulExact n = theorem
  (holds (n >= 0 && n <= 1000000 && n `mod` 10 == 0) ==> ((n / 10) * 10 === n + 0))
  qed

-- | Structural `Array.uncons` recursion with `acc * 10 + d` splits cleanly over append.
parseNatFromAppend :: Array Char -> Array Char -> Int -> Int -> Theorem
parseNatFromAppend xs ys limit acc = theorem
  ( parseNatFrom (xs <> ys) limit acc === case parseNatFrom xs limit acc of
      Nothing -> Nothing
      Just mid -> parseNatFrom ys limit mid
  )
  case Array.uncons xs of
    Nothing -> qed
    Just { head, tail } -> case charDigitCode head of
      Nothing -> qed
      Just d -> case acc < 0 || acc > limit of
        true -> qed
        false -> case acc * 10 + d > limit of
          true -> qed
          false -> by [ parseNatFromAppend tail ys limit (acc * 10 + d) ]

-- | `Array.unsnoc` works smoothly in recursive helpers and concrete/symbolic proofs.
unsnocSnocRoundTrip :: forall a. Array a -> a -> Theorem
unsnocSnocRoundTrip xs x = theorem
  (Array.unsnoc (Array.snoc xs x) === if Array.length xs <= top then Just { init: xs, last: x } else Nothing)
  qed

trimSpacesUnsnocExamples :: Boolean
trimSpacesUnsnocExamples =
  trimSpacesUnsnoc "  Very Good Plus (VG+)  " == "Very Good Plus (VG+)"
    && trimSpacesUnsnoc "   " == ""

trimSpacesUnsnocHold :: Theorem
trimSpacesUnsnocHold = theorem (holds trimSpacesUnsnocExamples) qed

-- | Large `Char` match helpers inside recursive functions don't break termination proofs.
collapseFoldedExample :: Boolean
collapseFoldedExample =
  CodeUnits.fromCharArray (collapseFoldedChars (CodeUnits.toCharArray "ÉxÀ")) == "e-a"

collapseFoldedExampleHolds :: Theorem
collapseFoldedExampleHolds = theorem (holds collapseFoldedExample) qed

-- | Earlier `by [...]` bindings don't pollute `decreasing_by ps_ends` for later recursive calls.
stepNotePreservesValid :: Price -> Char -> Theorem
stepNotePreservesValid acc c = theorem
  (holds (isValidPrice acc) ==> holds (isValidPrice (stepNote acc c)))
  qed

foldNotesPreservesValid :: Array Char -> Price -> Theorem
foldNotesPreservesValid chars acc = theorem
  (holds (isValidPrice acc) ==> holds (isValidPrice (foldNotes acc chars)))
  case Array.uncons chars of
    Nothing -> qed
    Just { head, tail } ->
      by
        [ stepNotePreservesValid acc head
        , foldNotesPreservesValid tail (stepNote acc head)
        ]
