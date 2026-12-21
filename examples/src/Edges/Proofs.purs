-- | The edges of what JavaScript does. The tests also run these as JavaScript, so
-- | the checker's idea of a foreign function can't be wrong about them.
module Edges.Proofs where

import Prelude

import Data.Array as Array
import Data.Foldable (all, any, foldMap, foldl, foldr, sum)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as String
import Data.Traversable (traverse)
import Proof (Theorem, holds, qed, theorem)

indexing :: Boolean
indexing =
  Array.index [ 1, 2 ] (-1) == Nothing
    && Array.index [ 1, 2 ] 1 == Just 2
    && Array.index [ 1, 2 ] 2 == Nothing
    && Array.insertAt 2 9 [ 1, 2 ] == Just [ 1, 2, 9 ]
    && Array.insertAt 0 9 [ 1, 2 ] == Just [ 9, 1, 2 ]
    && Array.insertAt 3 9 [ 1, 2 ] == Nothing
    && Array.insertAt (-1) 9 [ 1, 2 ] == Nothing
    && Array.deleteAt 0 [ 1, 2 ] == Just [ 2 ]
    && Array.deleteAt 2 [ 1, 2 ] == Nothing
    && Array.deleteAt (-1) [ 1, 2 ] == Nothing
    && Array.updateAt 1 9 [ 1, 2 ] == Just [ 1, 9 ]
    && Array.updateAt 2 9 [ 1, 2 ] == Nothing
    && Array.findIndex (_ > 1) [ 1, 2, 3 ] == Just 1
    && Array.findIndex (_ > 3) [ 1, 2, 3 ] == Nothing

indexingHolds :: Theorem
indexingHolds = theorem (holds indexing) qed

slicing :: Boolean
slicing =
  Array.slice 1 3 [ 1, 2, 3, 4 ] == [ 2, 3 ]
    && Array.slice (-2) 4 [ 1, 2, 3, 4 ] == [ 3, 4 ]
    && Array.slice (-9) (-1) [ 1, 2, 3, 4 ] == [ 1, 2, 3 ]
    && Array.slice 3 1 [ 1, 2, 3, 4 ] == []
    && Array.slice 0 9 [ 1, 2 ] == [ 1, 2 ]
    && Array.take (-1) [ 1, 2 ] == []
    && Array.take 1 [ 1, 2 ] == [ 1 ]
    && Array.drop (-1) [ 1, 2 ] == [ 1, 2 ]
    && Array.drop 1 [ 1, 2 ] == [ 2 ]

slicingHolds :: Theorem
slicingHolds = theorem (holds slicing) qed

building :: Boolean
building =
  Array.range 1 3 == [ 1, 2, 3 ]
    && Array.range 3 1 == [ 3, 2, 1 ]
    && Array.range 2 2 == [ 2 ]
    && Array.replicate 2 7 == [ 7, 7 ]
    && Array.replicate (-1) 7 == []
    && Array.zipWith (+) [ 1, 2, 3 ] [ 10, 20 ] == [ 11, 22 ]
    && Array.concat [ [ 1 ], [], [ 2, 3 ] ] == [ 1, 2, 3 ]
    && Array.reverse [ 1, 2, 3 ] == [ 3, 2, 1 ]
    && Array.snoc [ 1 ] 2 == [ 1, 2 ]
    && ([ 1, 2 ] >>= \x -> [ x, x * 10 ]) == [ 1, 10, 2, 20 ]
    && ([ (_ + 1), (_ * 2) ] <*> [ 5, 6 ]) == [ 6, 7, 10, 12 ]
    && Array.last [ 1, 2 ] == Just 2
    && Array.init [ 1, 2 ] == Just [ 1 ]
    && mapWithIndex (+) [ 5, 5, 5 ] == [ 5, 6, 7 ]

buildingHolds :: Theorem
buildingHolds = theorem (holds building) qed

comparing :: Boolean
comparing =
  [ 1, 2 ] < [ 1, 3 ]
    && [ 1 ] < [ 1, 0 ]
    && [ 2 ] > [ 1, 9 ]
    && [ 1 ] /= [ 1, 1 ]
    && compare ([] :: Array Int) [] == EQ
    && "Z" < "a"
    && "a" < "ab"
    && "" < "a"
    && "b" > "ab"
    && false < true

comparingHolds :: Theorem
comparingHolds = theorem (holds comparing) qed

folding :: Boolean
folding =
  foldl (-) 10 [ 1, 2, 3 ] == 4
    && foldr (-) 10 [ 1, 2, 3 ] == -8
    && sum [ 1, 2, 3 ] == 6
    && any (_ > 2) [ 1, 2, 3 ]
    && not (all (_ > 2) [ 1, 2, 3 ])
    && foldMap (\x -> [ x, x ]) [ 1, 2 ] == [ 1, 1, 2, 2 ]
    && traverse (\x -> [ x, x + 10 ]) [ 1, 2 ] == [ [ 1, 2 ], [ 1, 12 ], [ 11, 2 ], [ 11, 12 ] ]
    && traverse (\x -> if x > 1 then Just x else Nothing) [ 1, 2 ] == Nothing

foldingHolds :: Theorem
foldingHolds = theorem (holds folding) qed

strings :: Boolean
strings =
  String.length "a😀" == 3
    && String.take 2 "hello" == "he"
    && String.take (-1) "hello" == ""
    && String.drop (-1) "hello" == "hello"
    && String.drop 9 "hello" == ""
    && String.toCharArray "ab" == [ 'a', 'b' ]
    && String.fromCharArray [ 'a', 'b' ] == "ab"
    && String.singleton 'a' == "a"
    && show 120 == "120"
    && show (-7) == "-7"
    && show 0 == "0"

stringsHold :: Theorem
stringsHold = theorem (holds strings) qed

infinity :: Number
infinity = 1.0 / 0.0

notANumber :: Number
notANumber = 0.0 / 0.0

numbers :: Boolean
numbers =
  notANumber /= notANumber
    && not (notANumber < 1.0)
    && not (notANumber <= notANumber)
    && 0.0 == 0.0 * (-1.0)
    && 1.0 / (0.0 * (-1.0)) == 0.0 - infinity
    && infinity - infinity /= infinity - infinity
    && infinity > 1.7976931348623157e308
    && 5.0e-324 / 2.0 == 0.0
    && 9007199254740992.0 + 1.0 == 9007199254740992.0
    && 0.1 * 3.0 == 0.30000000000000004
    && 1.0 / 3.0 == 0.3333333333333333
    && compare 1.0 2.0 == LT
    && compare notANumber 1.0 == GT
    && 2.0 >= 2.0
    && negate 2.5 == 0.0 - 2.5

numbersHold :: Theorem
numbersHold = theorem (holds numbers) qed
