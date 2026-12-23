module Features
  ( Price(..)
  , Tree(..) -- comment with ) inside export list
  , applyDiscount
  , barField
  , boundedSub
  , charDigit
  , charDigitCode
  , checkedAddPrice
  , classify
  , collapseFoldedChars
  , constantFn0
  , digitChar
  , foldAsciiAccent
  , foldNotes
  , greet
  , isOkStatus
  , isValidPrice
  , largest
  , mirror
  , parseNatFrom
  , priceTetri
  , siblingLoops
  , stepNote
  , sumPrices
  , trimSpacesUnsnoc
  , vowel
  ) -- comment between export list and where
  {- block comment before where -}
  where

import Prelude

import Data.Array as Array
import Data.Char as Char
import Data.Either (Either(..))
import Data.Function.Uncurried (Fn0, mkFn0)
import Data.List (List(..), (:))
import Data.Maybe (Maybe(..))
import Data.String.CodeUnits as CodeUnits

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

charDigitCode :: Char -> Maybe Int
charDigitCode c =
  let
    code = Char.toCharCode c
  in
    if code >= 48 && code <= 57 then Just (code - 48) else Nothing

parseNatFrom :: Array Char -> Int -> Int -> Maybe Int
parseNatFrom chars limit acc = case Array.uncons chars of
  Nothing -> Just acc
  Just { head, tail } -> case charDigitCode head of
    Nothing -> Nothing
    Just d ->
      if acc < 0 || acc > limit then
        Nothing
      else
        let
          next = acc * 10 + d
        in
          if next > limit then Nothing else parseNatFrom tail limit next

isOkStatus :: Int -> Boolean
isOkStatus = case _ of
  200 -> true
  201 -> true
  204 -> true
  _ -> false

newtype Price = Price Int

derive newtype instance Eq Price

isValidPrice :: Price -> Boolean
isValidPrice (Price t) = t >= 0 && t <= 100000000

priceTetri :: Price -> Int
priceTetri (Price t) = t

applyDiscount :: Int -> Maybe Price
applyDiscount whole
  | whole >= 1 && whole <= 1000000 = Just (Price (whole * 100 - 1))
  | otherwise = Nothing

boundedSub :: Int -> Int -> Maybe Int
boundedSub a b
  | a < 0 || a > 1000000 || b < 0 || b > 1000000 = Nothing
  | a < b = Nothing
  | otherwise = Just (a - b)

checkedAddPrice :: Price -> Price -> Maybe Price
checkedAddPrice (Price a) (Price b) =
  if a >= 0 && a <= 100000000 && b >= 0 && b <= 100000000 && a <= 100000000 - b then
    Just (Price (a + b))
  else
    Nothing

sumPrices :: Array Price -> Maybe Price
sumPrices xs = case Array.uncons xs of
  Nothing -> Just (Price 0)
  Just { head, tail } -> case sumPrices tail of
    Nothing -> Nothing
    Just rest -> checkedAddPrice head rest

trimSpacesUnsnoc :: String -> String
trimSpacesUnsnoc = CodeUnits.fromCharArray <<< dropRight <<< dropLeft <<< CodeUnits.toCharArray
  where
  dropLeft xs = case Array.uncons xs of
    Just { head: ' ', tail } -> dropLeft tail
    _ -> xs
  dropRight xs = case Array.unsnoc xs of
    Just { init, last: ' ' } -> dropRight init
    _ -> xs

-- | A large `Char` match used inside a recursive function (regression for termination checking).
foldAsciiAccent :: Char -> Maybe Char
foldAsciiAccent = case _ of
  'À' -> Just 'a'
  'Á' -> Just 'a'
  'Â' -> Just 'a'
  'Ã' -> Just 'a'
  'Ä' -> Just 'a'
  'Å' -> Just 'a'
  'Ç' -> Just 'c'
  'È' -> Just 'e'
  'É' -> Just 'e'
  'Ê' -> Just 'e'
  'Ë' -> Just 'e'
  'Ì' -> Just 'i'
  'Í' -> Just 'i'
  'Î' -> Just 'i'
  'Ï' -> Just 'i'
  'Ñ' -> Just 'n'
  'Ò' -> Just 'o'
  'Ó' -> Just 'o'
  'Ô' -> Just 'o'
  'Õ' -> Just 'o'
  'Ö' -> Just 'o'
  'Ø' -> Just 'o'
  'Ù' -> Just 'u'
  'Ú' -> Just 'u'
  'Û' -> Just 'u'
  'Ü' -> Just 'u'
  'Ý' -> Just 'y'
  'à' -> Just 'a'
  'á' -> Just 'a'
  'â' -> Just 'a'
  'ã' -> Just 'a'
  'ä' -> Just 'a'
  'å' -> Just 'a'
  'ç' -> Just 'c'
  'è' -> Just 'e'
  'é' -> Just 'e'
  'ê' -> Just 'e'
  'ë' -> Just 'e'
  'ì' -> Just 'i'
  'í' -> Just 'i'
  'î' -> Just 'i'
  'ï' -> Just 'i'
  'ñ' -> Just 'n'
  'ò' -> Just 'o'
  'ó' -> Just 'o'
  'ô' -> Just 'o'
  'õ' -> Just 'o'
  'ö' -> Just 'o'
  'ø' -> Just 'o'
  'ù' -> Just 'u'
  'ú' -> Just 'u'
  'û' -> Just 'u'
  'ü' -> Just 'u'
  'ý' -> Just 'y'
  'ÿ' -> Just 'y'
  _ -> Nothing

collapseFoldedChars :: Array Char -> Array Char
collapseFoldedChars = go true []
  where
  go prevDash acc chars = case Array.uncons chars of
    Nothing -> acc
    Just { head, tail } -> case foldAsciiAccent head of
      Just c -> go false (Array.snoc acc c) tail
      Nothing ->
        if prevDash then go true acc tail
        else go true (Array.snoc acc '-') tail

stepNote :: Price -> Char -> Price
stepNote (Price acc) c = case foldAsciiAccent c of
  Just _ -> if acc >= 0 && acc <= 99999999 then Price (acc + 1) else Price acc
  Nothing -> Price acc

foldNotes :: Price -> Array Char -> Price
foldNotes acc chars = case Array.uncons chars of
  Nothing -> acc
  Just { head, tail } -> foldNotes (stepNote acc head) tail
