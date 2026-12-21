module Lists where

data List a = Nil | Cons a (List a)

append :: forall a. List a -> List a -> List a
append Nil ys = ys
append (Cons x xs) ys = Cons x (append xs ys)

reverse :: forall a. List a -> List a
reverse Nil = Nil
reverse (Cons x xs) = append (reverse xs) (Cons x Nil)
