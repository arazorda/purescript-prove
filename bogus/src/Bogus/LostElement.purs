module Bogus.LostElement where

import Proof (Theorem, by, qed, theorem, (===))

data List a = Nil | Cons a (List a)

append :: forall a. List a -> List a -> List a
append Nil ys = ys
append (Cons _ xs) ys = append xs ys

appendNil :: forall a. List a -> Theorem
appendNil xs = theorem (append xs Nil === xs) case xs of
  Nil -> qed
  Cons _ rest -> by [ appendNil rest ]
