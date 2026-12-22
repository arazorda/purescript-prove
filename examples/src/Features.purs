module Features
  ( Tree(..) -- comment with ) inside export list
  , barField
  , charDigit
  , classify
  , constantFn0
  , digitChar
  , greet
  , isOkStatus
  , largest
  , mirror
  , siblingLoops
  , vowel
  ) -- comment between export list and where
  {- block comment before where -}
  where

import Prelude

import Data.Either (Either(..))
import Data.Function.Uncurried (Fn0, mkFn0)
import Data.List (List(..), (:))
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

-- | Two sibling `where go` functions with different types in separate equations.
siblingLoops :: Either Int (List Int) -> Int
siblingLoops (Left x) = go x 0
  where
  go n acc
    | n <= 0 = acc
    | otherwise = go (n - 1) (acc + x)
siblingLoops (Right x) = go x
  where
  go Nil = 0
  go (y : ys) = y + go ys

barField :: forall r. { "|r" :: Int | r } -> Int
barField x = x."|r"

constantFn0 :: Fn0 Int
constantFn0 = mkFn0 \_ -> hiddenAnswer

hiddenAnswer :: Int
hiddenAnswer = 42

digitChar :: Int -> Char
digitChar = case _ of
  0 -> '0'
  1 -> '1'
  2 -> '2'
  3 -> '3'
  4 -> '4'
  5 -> '5'
  6 -> '6'
  7 -> '7'
  8 -> '8'
  9 -> '9'
  _ -> '?'

charDigit :: Char -> Maybe Int
charDigit = case _ of
  '0' -> Just 0
  '1' -> Just 1
  '2' -> Just 2
  '3' -> Just 3
  '4' -> Just 4
  '5' -> Just 5
  '6' -> Just 6
  '7' -> Just 7
  '8' -> Just 8
  '9' -> Just 9
  _ -> Nothing

isOkStatus :: Int -> Boolean
isOkStatus = case _ of
  200 -> true
  201 -> true
  204 -> true
  _ -> false
