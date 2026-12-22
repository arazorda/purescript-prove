module Edges.Values where

import Prelude

import Data.Array (length, nub)
import Data.Generic.Rep (class Generic)
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple)
import Proof.Machine (small, values, valuesFrom)

data Shape = Dot | Line { from :: Int, dashed :: Boolean } | Label (Maybe String) Char

derive instance Eq Shape
derive instance Ord Shape
derive instance Generic Shape _

-- | How many values there are, and that none comes twice.
valuesOfTypes :: Boolean
valuesOfTypes =
  sizes (values :: Array Shape) == 1 + 7 * 2 + 4 * 2
    && sizes (values :: Array (Tuple Ordering Boolean)) == 6
    && values == [ { a: false, b: unit }, { a: true, b: unit } ]
    && valuesFrom small { ints = [ 0, 100 ] } == [ Nothing, Just 0, Just 100 ]
    && sizes (valuesFrom small { longest = 3 } :: Array (Array Int)) == 1 + 7 + 49 + 343
  where
  sizes :: forall a. Ord a => Array a -> Int
  sizes xs = if length (nub xs) == length xs then length xs else (-1)
