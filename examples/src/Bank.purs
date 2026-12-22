-- | Int, guards, Maybe, type classes and anonymous records.
module Bank where

import Prelude

import Data.Maybe (Maybe(..))

type Account = { balance :: Int, owner :: String }

withdraw :: Int -> Account -> Maybe Account
withdraw amount account
  | amount < 0 = Nothing
  | amount <= account.balance = Just account { balance = account.balance - amount }
  | otherwise = Nothing

balanceOf :: Maybe Account -> Int
balanceOf Nothing = 0
balanceOf (Just account) = account.balance

deposit :: Int -> Account -> Account
deposit amount account = account { balance = account.balance + amount }

data List a = Nil | Cons a (List a)

derive instance Eq a => Eq (List a)

class Size a where
  size :: a -> Int

instance Size a => Size (List a) where
  size Nil = 0
  size (Cons x xs) = size x + size xs

concat :: forall a. List a -> List a -> List a
concat Nil ys = ys
concat (Cons x xs) ys = Cons x (concat xs ys)

member :: forall a. Eq a => a -> List a -> Boolean
member _ Nil = false
member x (Cons y ys) = x == y || member x ys

fee :: Int -> Int
fee 0 = 0
fee 1 = 5
fee _ = 10
