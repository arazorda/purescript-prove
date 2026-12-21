module Bank.Proofs where

import Prelude

import Bank (class Size, Account, Cents(..), Currency, List(..), concat, balanceOf, deposit, fee, member, size, withdraw)
import Data.Maybe (Maybe(..))
import Proof (Law, Theorem, by, holds, qed, theorem, (===), (==>))

noOverdraft :: Int -> Account -> Theorem
noOverdraft amount account = theorem
  (holds (account.balance >= 0) ==> holds (balanceOf (withdraw amount account) >= 0))
  qed

tooMuchIsRefused :: Int -> Account -> Theorem
tooMuchIsRefused amount account = theorem
  (holds (amount > account.balance) ==> withdraw amount account === Nothing)
  qed

-- | True even when the sum wraps around.
withdrawUndoesDeposit :: Int -> Account -> Theorem
withdrawUndoesDeposit amount account = theorem
  (holds (amount >= 0) ==> holds (amount <= (deposit amount account).balance) ==> withdraw amount (deposit amount account) === Just account)
  qed

currencyEqReflexive :: Currency -> Theorem
currencyEqReflexive c = theorem (holds (c == c)) qed

centsEq :: Int -> Int -> Theorem
centsEq a b = theorem (holds (Cents a == Cents b) ==> a === b) qed

listEqReflexive :: List Int -> Theorem
listEqReflexive xs = theorem (holds (xs == xs)) case xs of
  Nil -> qed
  Cons _ rest -> by [ listEqReflexive rest ]

sizeConcat :: forall a. Size a => List a -> List a -> Theorem
sizeConcat xs ys = theorem (size (concat xs ys) === size xs + size ys) case xs of
  Nil -> qed
  Cons _ rest -> by [ sizeConcat rest ys ]

memberConcat :: forall a. Eq a => a -> List a -> List a -> Theorem
memberConcat x xs ys = theorem (member x (concat xs ys) === (member x xs || member x ys)) case xs of
  Nil -> qed
  Cons _ rest -> by [ memberConcat x rest ys ]

-- | Laws can be named and reused.
atMostTen :: Int -> Law
atMostTen n = holds (n <= 10)

feeIsCapped :: Int -> Theorem
feeIsCapped n = theorem (atMostTen (fee n)) qed

ownsItsName :: Theorem
ownsItsName = theorem (holds ("a" <> "b" == "ab" && "a" /= "é")) qed
