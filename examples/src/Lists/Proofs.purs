module Lists.Proofs where

import Lists (List(..), append, reverse)
import Proof (Theorem, by, qed, theorem, (===))

appendNil :: forall a. List a -> Theorem
appendNil xs = theorem (append xs Nil === xs) case xs of
  Nil -> qed
  Cons _ rest -> by [ appendNil rest ]

appendAssoc :: forall a. List a -> List a -> List a -> Theorem
appendAssoc xs ys zs = theorem (append (append xs ys) zs === append xs (append ys zs)) case xs of
  Nil -> qed
  Cons _ rest -> by [ appendAssoc rest ys zs ]

reverseAppend :: forall a. List a -> List a -> Theorem
reverseAppend xs ys = theorem (reverse (append xs ys) === append (reverse ys) (reverse xs)) case xs of
  Nil -> by [ appendNil (reverse ys) ]
  Cons x rest -> by
    [ reverseAppend rest ys
    , appendAssoc (reverse ys) (reverse rest) (Cons x Nil)
    ]

reverseTwice :: forall a. List a -> Theorem
reverseTwice xs = theorem (reverse (reverse xs) === xs) case xs of
  Nil -> qed
  Cons x rest -> by [ reverseTwice rest, reverseAppend (reverse rest) (Cons x Nil) ]
