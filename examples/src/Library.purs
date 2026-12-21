-- | Library code is checked from its own source.
module Library where

import Prelude

import Data.Array as Array
import Data.List (List)
import Data.List as List
import Data.Maybe (Maybe(..))

lengthOf :: forall a. List a -> Int
lengthOf = List.length

total :: Array Int -> Int
total xs = case Array.uncons xs of
  Nothing -> 0
  Just { head, tail } -> head + total tail

firstOr :: forall a. a -> Array a -> a
firstOr default xs = case Array.head xs of
  Nothing -> default
  Just x -> x
