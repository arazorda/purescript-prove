module Features where

import Prelude

import Data.Maybe (Maybe(..))

-- | When its guards fail, a case falls through to the ones after it.
classify :: Maybe Int -> Boolean -> String
classify (Just n) _ | n > 100 = "big"
classify (Just 7) _ = "lucky"
classify (Just n) loud
  | n < 0, loud = "NEGATIVE"
  | n < 0 = "negative"
classify Nothing true = "NOTHING"
classify _ _ = "plain"

vowel :: Char -> Boolean
vowel = case _ of
  'a' -> true
  'e' -> true
  _ -> false

greet :: String -> String
greet "" = "hello"
greet name = "hello " <> name

data Tree a = Leaf | Node (Tree a) a (Tree a)

instance Functor Tree where
  map _ Leaf = Leaf
  map f (Node l x r) = Node (map f l) (f x) (map f r)

mirror :: forall a. Tree a -> Tree a
mirror Leaf = Leaf
mirror (Node l x r) = Node (mirror r) x (mirror l)

largest :: forall a. Ord a => a -> a -> a
largest a b = if a > b then a else b
