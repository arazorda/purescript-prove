-- | Types that are defined in terms of each other, or of themselves.
module Trees where

import Prelude

data Tree a = Node a (Forest a)

data Forest a = Empty | Grow (Tree a) (Forest a)

size :: forall a. Tree a -> Int
size (Node _ kids) = 1 + sizes kids

sizes :: forall a. Forest a -> Int
sizes Empty = 0
sizes (Grow tree rest) = size tree + sizes rest

mapTree :: forall a b. (a -> b) -> Tree a -> Tree b
mapTree f (Node x kids) = Node (f x) (mapForest f kids)

mapForest :: forall a b. (a -> b) -> Forest a -> Forest b
mapForest _ Empty = Empty
mapForest f (Grow tree rest) = Grow (mapTree f tree) (mapForest f rest)

data Next = Stop | More Chain

newtype Chain = Chain { label :: Int, next :: Next }

labelOf :: Chain -> Int
labelOf (Chain c) = c.label

relabel :: Int -> Chain -> Chain
relabel label (Chain c) = Chain (c { label = label })
