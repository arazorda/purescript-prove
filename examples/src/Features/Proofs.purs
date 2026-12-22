module Features.Proofs where

import Prelude

import Data.Maybe (Maybe(..))
import Features (Tree(..), classify, greet, largest, mirror, vowel)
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

casesFallThroughHolds :: Theorem
casesFallThroughHolds = theorem (holds casesFallThrough) qed

literalsHold :: Theorem
literalsHold = theorem (holds literals) qed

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
