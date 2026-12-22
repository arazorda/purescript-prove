-- | Library code is checked from its own source.
module Library where

import Prelude

import Control.Monad.State (State, modify_)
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

addTwo :: State Int Unit
addTwo = modify_ (_ + 1) *> modify_ (_ + 1)
