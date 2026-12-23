-- | One call for each function that the checker has a model of. The tests also run these
-- | as JavaScript, so a wrong model, or the wrong one, can't go unnoticed.
module Edges.Proofs where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmpty
import Data.Foldable (all, any, foldMap, foldl, foldr)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Int as Int
import Data.Int.Bits (and, complement, or, shl, shr, xor, zshr)
import Data.Maybe (Maybe(..))
import Data.Number as Number
import Data.String (Pattern(..), Replacement(..))
import Data.String as String
import Data.String.CodeUnits as Units
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..), fst)
import Proof (Theorem, holds, qed, theorem, (===))

arrays :: Boolean
arrays =
  Array.index [ 1, 2 ] (-1) == Nothing
    && Array.insertAt 2 9 [ 1, 2 ] == Just [ 1, 2, 9 ]
    && Array.insertAt 3 9 [ 1, 2 ] == Nothing
    && Array.deleteAt 0 [ 1, 2 ] == Just [ 2 ]
    && Array.updateAt 2 9 [ 1, 2 ] == Nothing
    && Array.findIndex (_ > 1) [ 1, 2, 3 ] == Just 1
    && Array.findLastIndex (_ < 3) [ 1, 2, 3 ] == Just 1
    && Array.slice (-9) (-1) [ 1, 2, 3, 4 ] == [ 1, 2, 3 ]
    && Array.take (-1) [ 1, 2 ] == []
    && Array.range 3 1 == [ 3, 2, 1 ]
    && Array.replicate (-1) 7 == []
    && Array.zipWith (-) [ 1, 2, 3 ] [ 10, 20 ] == [ -9, -18 ]
    && Array.concat [ [ 1 ], [], [ 2, 3 ] ] == [ 1, 2, 3 ]
    && Array.reverse [ 1, 2, 3 ] == [ 3, 2, 1 ]
    && ([ (_ + 1), (_ * 2) ] <*> [ 5, 6 ]) == [ 6, 7, 10, 12 ]
    && mapWithIndex (-) [ 5, 5, 5 ] == [ -5, -4, -3 ]
    && Array.scanl (-) 0 [ 1, 2, 3 ] == [ -1, -3, -6 ]
    && Array.scanr (-) 0 [ 1, 2, 3 ] == [ 2, -1, 3 ]
    && Array.partition (_ > 1) [ 1, 2 ] == { yes: [ 2 ], no: [ 1 ] }

arraysHold :: Theorem
arraysHold = theorem (holds arrays) qed

folds :: Boolean
folds =
  foldl (-) 10 [ 1, 2, 3 ] == 4
    && foldr (-) 10 [ 1, 2, 3 ] == -8
    && any (_ > 2) [ 1, 2, 3 ]
    && not (all (_ > 2) [ 1, 2, 3 ])
    && foldMap (\x -> [ x, x ]) [ 1, 2 ] == [ 1, 1, 2, 2 ]
    && traverse (\x -> [ x, x + 10 ]) [ 1, 2 ] == [ [ 1, 2 ], [ 1, 12 ], [ 11, 2 ], [ 11, 12 ] ]
    && Array.fromFoldable (Just 1) == [ 1 ]
    && [ 1 ] < [ 1, 0 ]
    && [ 2 ] > [ 1, 9 ]
    && "Z" < "a"
    && false < true

foldsHold :: Theorem
foldsHold = theorem (holds folds) qed

-- | Sorting keeps the order of what compares as equal.
sorted :: Boolean
sorted =
  Array.sortWith fst [ Tuple 2 "a", Tuple 1 "b", Tuple 2 "c", Tuple 1 "d" ] == [ Tuple 1 "b", Tuple 1 "d", Tuple 2 "a", Tuple 2 "c" ]
    && Array.nub [ 3, 1, 3, 2, 1 ] == [ 3, 1, 2 ]
    && Array.nubByEq (\x y -> x == y + 1) [ 3, 2, 1 ] == [ 3, 1 ]
    && map NonEmpty.toArray (Array.groupBy (\x y -> x < y) [ 1, 3, 2, 1, 5 ]) == [ [ 1, 3, 2 ], [ 1, 5 ] ]
    && Array.intersperse 0 [ 1, 2, 3 ] == [ 1, 0, 2, 0, 3 ]
    && Array.deleteBy (\x y -> x == y + 1) 3 [ 3, 2, 1 ] == [ 3, 1 ]

sortedHolds :: Theorem
sortedHolds = theorem (holds sorted) qed

strings :: Boolean
strings =
  Units.indexOf' (Pattern "") 6 "hello" == Nothing
    && Units.lastIndexOf (Pattern "l") "hello" == Just 3
    && Units.lastIndexOf' (Pattern "l") 2 "hello" == Just 2
    && String.stripSuffix (Pattern "he") "hello" == Nothing
    && String.split (Pattern ",") "a,b,,c" == [ "a", "b", "", "c" ]
    && String.joinWith ", " [ "a", "b" ] == "a, b"
    && Units.slice (-3) (-1) "hello" == "ll"
    && (Units.splitAt 1 "ab").before == "a"
    && String.trim " \t\n a b \x3000\xFEFF" == "a b"
    && String.replace (Pattern "a") (Replacement "b") "aa" == "ba"
    && String.replaceAll (Pattern "a") (Replacement "bc") "aXa" == "bcXbc"
    && Units.charAt 1 "ab" == Just 'b'
    && Units.toChar "ab" == Nothing
    && Units.countPrefix (_ /= 'c') "abcab" == 2
    && Units.fromCharArray (Units.toCharArray "ab") == "ab"
    && show "\n\"\x0000012" == "\"\\n\\\"\\1\\&2\""
    && show '\'' == "'\\''"
    && show [ 1, -2 ] == "[1,-2]"

stringsHold :: Theorem
stringsHold = theorem (holds strings) qed

-- | 😀 takes two code units, and half of it is a string too.
points :: Boolean
points =
  String.length "a😀b" == 3
    && String.take 2 "a😀b" == "a😀"
    && String.drop 2 "a😀b" == "b"
    && String.codePointAt 1 "a😀b" == String.codePointAt 0 "😀"
    && String.fromCodePointArray (String.toCodePointArray "a😀b") == "a😀b"
    && String.singleton (String.codePointFromChar 'a') == "a"
    && String.countPrefix (_ == String.codePointFromChar 'a') "aab" == 2

pointsHold :: Theorem
pointsHold = theorem (holds points) qed

-- Exercise partial application and the EuclideanRing dictionary as well as direct division.
divide :: forall a. EuclideanRing a => a -> a -> a
divide = div

ints :: Boolean
ints =
  2147483647 + 1 == (-2147483647) - 1
    && 65536 * 65536 == 0
    && 2147483647 * 2147483647 == 0
    && (-7) / 2 == (-4)
    && (-7) / (-2) == 4
    && (-7) `mod` 2 == 1
    && 7 / 0 == 0
    && divide (bottom :: Int) (-1) > top
    && Int.toNumber (divide (bottom :: Int) (-1)) == 2147483648.0
    && divide (bottom :: Int) (-1) + 0 == bottom
    && map (divide 0) [ -5 ] == [ 0 ]
    && 1.0 / Int.toNumber (divide 0 (-5)) < 0.0
    && 1.0 / Int.toNumber (divide (divide 0 (-5)) (-1)) > 0.0
    && map (\n -> 1.0 / Int.toNumber n < 0.0) (Int.fromNumber (0.0 * (-1.0))) == Just true
    && 7 `mod` 0 == 0
    && Int.quot (-7) 2 == -3
    && Int.rem (-7) 2 == -1
    && and 6 (-4) == 4
    && or 6 (-8) == -2
    && xor 6 3 == 5
    && complement 0 == -1
    && shl 1 (-1) == bottom
    && shr (-8) 33 == -4
    && zshr (-1) 1 == top
    && zshr (-8) 33 == 2147483644
    && zshr bottom (-1) == 1
    && zshr top 32 == top

intsHold :: Theorem
intsHold = theorem (holds ints) qed

numbers :: Boolean
numbers =
  Number.nan /= Number.nan
    && not (Number.nan <= Number.nan)
    && compare Number.nan 1.0 == GT
    && 0.0 == 0.0 * (-1.0)
    && 1.0 / 3.0 == 0.3333333333333333
    && 5.0e-324 / 2.0 == 0.0
    && 9007199254740992.0 + 1.0 - 1.0 == 9007199254740991.0
    && Number.floor (-0.5) == -1.0
    && 1.0 / Number.ceil (-0.5) == -Number.infinity
    && Number.trunc (-2.7) == -2.0
    && Number.round (-2.5) == -2.0
    && Number.abs (-2.5) == 2.5
    && Number.sqrt 2.0 == 1.4142135623730951
    && not (Number.isFinite Number.infinity)
    && Int.toNumber (-3) == -3.0
    && Int.fromNumber 3.5 == Nothing
    && Int.fromNumber (-2147483648.0) == Just bottom
    && Int.ceil 1.0e10 == top

numbersHold :: Theorem
numbersHold = theorem (holds numbers) qed

-- | True for any comparison.
sortKeepsLength :: forall a. Ord a => Array a -> Theorem
sortKeepsLength xs = theorem (holds (Array.length (Array.sort xs) == Array.length xs)) qed

-- | Algebraic library laws proved directly from Models.lean lemmas.
trimIdempotent :: String -> Theorem
trimIdempotent s = theorem (String.trim (String.trim s) === String.trim s) qed

arrayEqRefl :: Array Int -> Theorem
arrayEqRefl xs = theorem (holds (xs == xs)) qed

-- Addition coerces to a signed word, while length can exceed top.
arrayLengthAppend :: forall a. Array a -> Array a -> Theorem
arrayLengthAppend xs ys = theorem (Array.length (xs <> ys) + 0 === Array.length xs + Array.length ys) qed

partitionLengths :: (Int -> Boolean) -> Array Int -> Theorem
partitionLengths f xs = theorem
  (Array.length (Array.partition f xs).yes + Array.length (Array.partition f xs).no === Array.length xs + 0)
  qed
