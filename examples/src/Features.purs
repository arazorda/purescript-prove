-- | One function per language feature, to show what the checker understands.
module Features where

import Prelude

import Data.Either (Either(..))
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.Tuple (Tuple, fst, snd, swap)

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

data Even = Zero | EvenNext Odd
data Odd = OddNext Even

data Nat = Z | S Nat

isEven :: Nat -> Boolean
isEven Z = true
isEven (S n) = isOdd n

isOdd :: Nat -> Boolean
isOdd Z = false
isOdd (S n) = isEven n

double :: Nat -> Nat
double Z = Z
double (S n) = S (S (double n))

data Tree a = Leaf | Node (Tree a) a (Tree a)

instance Functor Tree where
  map _ Leaf = Leaf
  map f (Node l x r) = Node (map f l) (f x) (map f r)

mirror :: forall a. Tree a -> Tree a
mirror Leaf = Leaf
mirror (Node l x r) = Node (mirror r) x (mirror l)

type Point = { x :: Int, y :: Int }

flipPoint :: Point -> { x :: Int, y :: Int }
flipPoint { x, y } = { x: y, y: x }

largest :: forall a. Ord a => a -> a -> a
largest a b = if a > b then a else b

describe :: Either String (Tuple Int Int) -> Int
describe = case _ of
  Left _ -> 0
  Right pair ->
    let
      total = fst pair + snd pair
    in
      total * 2

orZero :: Maybe Int -> Int
orZero = fromMaybe 0

isJust' :: forall a. Maybe a -> Boolean
isJust' = maybe false (const true)

both :: forall a b. Tuple a b -> Tuple b a
both = swap
