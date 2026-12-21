-- | The edges of `Data.Int`, `Data.Number` and sorting.
module Edges.Numbers.Proofs where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmpty
import Data.Either (Either(..))
import Data.Int as Int
import Data.Int.Bits (and, complement, or, shl, shr, xor, zshr)
import Data.Maybe (Maybe(..))
import Data.Number as Number
import Data.Tuple (Tuple(..), fst)
import Proof (Theorem, holds, qed, theorem)

ints :: Boolean
ints =
  Int.quot (-7) 2 == -3
    && Int.quot 7 0 == 0
    && Int.quot bottom (-1) == bottom
    && Int.rem (-7) 2 == -1
    && Int.rem 7 (-2) == 1
    && Int.pow 2 10 == 1024
    && Int.pow (-3) 3 == -27
    && Int.pow 0 0 == 1
    && Int.pow 2 32 == 0
    && Int.pow 2 31 == bottom
    && Int.toStringAs Int.hexadecimal (-255) == "-ff"
    && Int.toStringAs Int.binary 5 == "101"
    && Int.toStringAs Int.binary bottom == "-10000000000000000000000000000000"
    && Int.fromString "42" == Just 42
    && Int.fromString "-42" == Just (-42)
    && Int.fromString "+42" == Just 42
    && Int.fromString "007" == Just 7
    && Int.fromString "" == Nothing
    && Int.fromString "-" == Nothing
    && Int.fromString "4 2" == Nothing
    && Int.fromString "2147483647" == Just top
    && Int.fromString "2147483648" == Nothing
    && Int.fromString "-2147483648" == Just bottom
    && Int.fromStringAs Int.hexadecimal "fF" == Just 255
    && Int.fromStringAs Int.binary "12" == Nothing

intsHold :: Theorem
intsHold = theorem (holds ints) qed

bits :: Boolean
bits =
  and 6 (-4) == 4
    && or 6 (-8) == -2
    && xor 6 3 == 5
    && complement 0 == -1
    && shl 1 31 == bottom
    && shl 1 32 == 1
    && shl 1 (-1) == bottom
    && shr (-8) 1 == -4
    && shr (-8) 33 == -4
    && zshr (-1) 28 == 15
    && zshr (-1) 1 == top
    && zshr 8 (-31) == 4

bitsHold :: Theorem
bitsHold = theorem (holds bits) qed

rounding :: Boolean
rounding =
  Number.floor 2.7 == 2.0
    && Number.floor (-2.1) == -3.0
    && Number.floor (-0.5) == -1.0
    && Number.floor 5000000000.5 == 5000000000.0
    && Number.floor (-5000000000.5) == -5000000001.0
    && Number.floor 1.0e300 == 1.0e300
    && Number.isNaN (Number.floor Number.nan)
    && Number.floor (-9007199254740992.0) == -9007199254740992.0
    && Number.ceil 2.1 == 3.0
    && Number.ceil (-2.7) == -2.0
    && 1.0 / Number.ceil (-0.5) == -1.0 / 0.0
    && Number.trunc (-2.7) == -2.0
    && Number.trunc 2.7 == 2.0
    && Number.round 2.5 == 3.0
    && Number.round (-2.5) == -2.0
    && Number.round (-2.6) == -3.0
    && Number.round 0.49999999999999994 == 0.0
    && 1.0 / Number.round (-0.5) == -1.0 / 0.0
    && 1.0 / Number.floor 0.5 == 1.0 / 0.0
    && Number.abs (-2.5) == 2.5
    && Number.sqrt 2.0 == 1.4142135623730951
    && Number.isNaN (Number.sqrt (-1.0))
    && Number.isNaN Number.nan
    && not (Number.isFinite Number.infinity)
    && not (Number.isFinite Number.nan)
    && Number.isFinite 1.0e308

roundingHolds :: Theorem
roundingHolds = theorem (holds rounding) qed

converting :: Boolean
converting =
  Int.toNumber (-3) == -3.0
    && Int.toNumber top == 2147483647.0
    && Int.fromNumber 3.0 == Just 3
    && Int.fromNumber 3.5 == Nothing
    && Int.fromNumber 2147483648.0 == Nothing
    && Int.fromNumber (-2147483648.0) == Just bottom
    && Int.fromNumber Number.nan == Nothing
    && Int.floor 2.7 == 2
    && Int.round (-2.5) == -2
    && Int.trunc (-2.7) == -2
    && Int.ceil 1.0e10 == top

convertingHolds :: Theorem
convertingHolds = theorem (holds converting) qed

-- | `0 / -5` is JavaScript's other zero, so more than this can't be proved.
zero :: Theorem
zero = theorem (holds (Int.toNumber 0 == 0.0)) qed

-- | Sorting keeps the order of what compares as equal, and does something even
-- | when the comparison makes no sense.
sorting :: Boolean
sorting =
  Array.sort [ 3, 1, 2, 5, 4 ] == [ 1, 2, 3, 4, 5 ]
    && Array.sort ([] :: Array Int) == []
    && Array.sortWith fst [ Tuple 2 "a", Tuple 1 "b", Tuple 2 "c", Tuple 1 "d" ] == [ Tuple 1 "b", Tuple 1 "d", Tuple 2 "a", Tuple 2 "c" ]
    && Array.sortBy (\_ _ -> GT) [ 1, 2, 3, 4, 5 ] == [ 5, 4, 3, 2, 1 ]
    && Array.sortBy (\x y -> if x == 3 || y == 3 then GT else compare y x) [ 1, 3, 2, 5, 4, 3, 7 ] == [ 7, 3, 5, 4, 2, 3, 1 ]

sortingHolds :: Theorem
sortingHolds = theorem (holds sorting) qed

more :: Boolean
more =
  (Array.partition (_ > 1) [ 1, 2, 3 ]).yes == [ 2, 3 ]
    && (Array.partition (_ > 1) [ 1, 2, 3 ]).no == [ 1 ]
    && Array.findMap (\x -> if x > 1 then Just (x * 10) else Nothing) [ 1, 2, 3 ] == Just 20
    && Array.find (_ > 1) [ 1, 2, 3 ] == Just 2
    && Array.find (_ > 3) [ 1, 2, 3 ] == Nothing
    && Array.findLastIndex (_ < 3) [ 1, 2, 3 ] == Just 1
    && Array.scanl (+) 0 [ 1, 2, 3 ] == [ 1, 3, 6 ]
    && Array.scanr (-) 0 [ 1, 2, 3 ] == [ 2, -1, 3 ]
    && Array.fromFoldable (Just 1) == [ 1 ]
    && Array.elem 2 [ 1, 2 ]
    && Array.nubEq [ 1, 2, 1 ] == [ 1, 2 ]
    && Array.nub [ 3, 1, 3, 2, 1 ] == [ 3, 1, 2 ]
    && Array.nubBy (\_ _ -> LT) [ 1, 2 ] == [ 1, 1, 2 ]
    && Array.nubByEq (\x y -> x == y + 1) [ 3, 2, 1 ] == [ 3, 1 ]
    && Array.intersperse 0 [ 1, 2, 3 ] == [ 1, 0, 2, 0, 3 ]
    && Array.intersperse 0 [ 1 ] == [ 1 ]
    && map NonEmpty.toArray (Array.groupBy (\x y -> x < y) [ 1, 3, 2, 1, 5 ]) == [ [ 1, 3, 2 ], [ 1, 5 ] ]
    && map NonEmpty.toArray (Array.group [ 1, 1, 2 ]) == [ [ 1, 1 ], [ 2 ] ]
    && Array.delete 2 [ 1, 2, 3, 2 ] == [ 1, 3, 2 ]
    && Array.deleteBy (\x y -> x == y + 1) 3 [ 3, 2, 1 ] == [ 3, 1 ]
    && Array.difference [ 1, 2, 2 ] [ 2, 5 ] == [ 1, 2 ]
    && Array.union [ 1, 2 ] [ 2, 3, 3 ] == [ 1, 2, 3 ]
    && Array.mapMaybe (\x -> if x > 1 then Just x else Nothing) [ 1, 2 ] == [ 2 ]
    && Array.partition (_ > 1) [ 1, 2 ] == { yes: [ 2 ], no: [ 1 ] }
    && (Left 1 :: Either Int Int) /= Right 1

moreHolds :: Theorem
moreHolds = theorem (holds more) qed

-- | True for any comparison.
sortKeepsLength :: forall a. Ord a => Array a -> Theorem
sortKeepsLength xs = theorem (holds (Array.length (Array.sort xs) == Array.length xs)) qed

sortKeepsAll :: forall a. Ord a => (a -> Boolean) -> Array a -> Theorem
sortKeepsAll p xs = theorem (holds (Array.any p (Array.sort xs) == Array.any p xs)) qed
