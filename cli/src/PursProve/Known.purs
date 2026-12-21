-- | Library functions that are written for speed and would be hard to prove things
-- | about, with simpler equations for them.
-- |
-- | None of this is trusted. Lean proves each equation from the library's own code.
-- | If that stops working, because the library changed, the equations are left out.
module PursProve.Known (Known, known) where

import Prelude

import Data.Array (concat)
import Data.Maybe (Maybe(..))
import Data.String (Pattern(..), Replacement(..), replaceAll, split)
import PursProve.CoreFn (QName(..))

type Known =
  { lines :: Array String
  -- | What the equations are called.
  , equations :: Array String
  }

known :: QName -> Maybe Known
known (QName home name) = case home, name of
  "Data.List.Types", "foldableList.foldr" -> Just (equations foldr)
  "Data.List.Types", "listMap" -> Just (equations listMap)
  "Data.List", "filter" -> Just (equations filter)
  "Data.List", "mapMaybe" -> Just (equations mapMaybe)
  "Data.List", "length" -> Just (equations length)
  _, _ -> Nothing
  where
  self = "«PS-»." <> (if home == "Data.List" then "«Data».«List».«" else "«Data».«List».«Types».«") <> name <> "»"
  equations proof =
    { equations: [ self <> ".«$nil»", self <> ".«$cons»" ]
    , lines: concat
        [ [ "ps_known" ]
        , split (Pattern "\n") (replaceAll (Pattern "LIST") (Replacement "«PS-».«Data».«List».«Types».«List»") (replaceAll (Pattern "SELF") (Replacement self) proof))
        , [ "ps_else", "def " <> self <> ".«$nil» := ()", "def " <> self <> ".«$cons» := ()", "ps_end" ]
        ]
    }

foldr :: String
foldr =
  """open «PS-».«Data».«List».«Types» «PS-».«Data».«Function» in
theorem SELF.«$loop» {A B : Type} (f : A → B → B) (c : B) (done ys : LIST A) :
    «foldableList.foldl.go» («flip» f) c («foldableList.foldr.go» done ys) = «foldableList.foldl.go» («flip» f) (SELF f c ys) done := by
  induction ys generalizing done c with
  | «Nil» => simp [«foldableList.foldr.go», «foldableList.foldr», «foldableList.foldl», «foldableList.foldl.go»]
  | «Cons» y ys ih =>
    have h : SELF f c (.«Cons» y ys) = f y (SELF f c ys) := by
      simpa [«foldableList.foldr», «foldableList.foldr.go», «foldableList.foldl», «foldableList.foldl.go», «flip»] using ih c (.«Cons» y .«Nil»)
    rw [h, «foldableList.foldr.go», ih, «foldableList.foldl.go»]; rfl
open «PS-».«Data».«List».«Types» «PS-».«Data».«Function» in
theorem SELF.«$nil» {A B : Type} (f : A → B → B) (b : B) : SELF f b .«Nil» = b := by
  simp [«foldableList.foldr.go», «foldableList.foldr», «foldableList.foldl», «foldableList.foldl.go»]
open «PS-».«Data».«List».«Types» «PS-».«Data».«Function» in
theorem SELF.«$cons» {A B : Type} (f : A → B → B) (b : B) (y : A) (ys : LIST A) : SELF f b (.«Cons» y ys) = f y (SELF f b ys) := by
  simpa [«foldableList.foldr», «foldableList.foldr.go», «foldableList.foldl», «foldableList.foldl.go», «flip»] using SELF.«$loop» f b (.«Cons» y .«Nil») ys"""

listMap :: String
listMap =
  """def SELF.«$simple» {A B : Type} (f : A → B) (xs : LIST A) : LIST B :=
  match xs with | .«Nil» => .«Nil» | .«Cons» y ys => .«Cons» (f y) (SELF.«$simple» f ys)
open «PS-».«Data».«List».«Types» in
theorem SELF.«$loop» {A B : Type} (f : A → B) (done : LIST (LIST A)) (xs : LIST A) :
    «listMap.chunkedRevMap» f done xs = «listMap.reverseUnrolledMap» f done (SELF.«$simple» f xs) := by
  match xs with
  | .«Cons» a (.«Cons» b (.«Cons» c ys)) =>
    rw [«listMap.chunkedRevMap», SELF.«$loop» f _ ys]
    simp [«listMap.reverseUnrolledMap», SELF.«$simple»]
  | .«Nil» => simp [«listMap.chunkedRevMap», SELF.«$simple»]
  | .«Cons» a .«Nil» => simp [«listMap.chunkedRevMap», SELF.«$simple»]
  | .«Cons» a (.«Cons» b .«Nil») => simp [«listMap.chunkedRevMap», SELF.«$simple»]
open «PS-».«Data».«List».«Types» in
theorem SELF.«$is» {A B : Type} (f : A → B) (xs : LIST A) : SELF f xs = SELF.«$simple» f xs := by
  simp [SELF, SELF.«$loop», «listMap.reverseUnrolledMap»]
theorem SELF.«$nil» {A B : Type} (f : A → B) : SELF f .«Nil» = .«Nil» := by
  simp [SELF.«$is», SELF.«$simple»]
theorem SELF.«$cons» {A B : Type} (f : A → B) (y : A) (ys : LIST A) : SELF f (.«Cons» y ys) = .«Cons» (f y) (SELF f ys) := by
  simp [SELF.«$is», SELF.«$simple»]"""

filter :: String
filter =
  """def SELF.«$simple» {A : Type} (p : A → Bool) (xs : LIST A) : LIST A :=
  match xs with | .«Nil» => .«Nil» | .«Cons» y ys => if p y then .«Cons» y (SELF.«$simple» p ys) else SELF.«$simple» p ys
open «PS-».«Data».«List» in
theorem SELF.«$loop» {A : Type} (p : A → Bool) (done xs : LIST A) : «filter.go» p done xs = «reverse.go» (SELF.«$simple» p xs) done := by
  induction xs generalizing done <;> grind [«filter.go», «reverse», «reverse.go», SELF.«$simple»]
open «PS-».«Data».«List» in
theorem SELF.«$is» {A : Type} (p : A → Bool) (xs : LIST A) : SELF p xs = SELF.«$simple» p xs := by
  simp [SELF, SELF.«$loop», «reverse.go»]
theorem SELF.«$nil» {A : Type} (p : A → Bool) : SELF p .«Nil» = .«Nil» := by
  simp [SELF.«$is», SELF.«$simple»]
theorem SELF.«$cons» {A : Type} (p : A → Bool) (y : A) (ys : LIST A) :
    SELF p (.«Cons» y ys) = if p y then .«Cons» y (SELF p ys) else SELF p ys := by
  simp [SELF.«$is», SELF.«$simple»]"""

mapMaybe :: String
mapMaybe =
  """open «PS-».«Data».«Maybe» in
def SELF.«$simple» {A B : Type} (f : A → «Maybe» B) (xs : LIST A) : LIST B :=
  match xs with
  | .«Nil» => .«Nil»
  | .«Cons» y ys => match f y with | .«Nothing» => SELF.«$simple» f ys | .«Just» z => .«Cons» z (SELF.«$simple» f ys)
open «PS-».«Data».«List» «PS-».«Data».«Maybe» in
theorem SELF.«$loop» {A B : Type} (f : A → «Maybe» B) (done : LIST B) (xs : LIST A) :
    «mapMaybe.go» f done xs = «reverse.go» (SELF.«$simple» f xs) done := by
  induction xs generalizing done <;> grind [«mapMaybe.go», «reverse», «reverse.go», SELF.«$simple»]
open «PS-».«Data».«List» «PS-».«Data».«Maybe» in
theorem SELF.«$is» {A B : Type} (f : A → «Maybe» B) (xs : LIST A) : SELF f xs = SELF.«$simple» f xs := by
  simp [SELF, SELF.«$loop», «reverse.go»]
open «PS-».«Data».«Maybe» in
theorem SELF.«$nil» {A B : Type} (f : A → «Maybe» B) : SELF f .«Nil» = .«Nil» := by
  simp [SELF.«$is», SELF.«$simple»]
open «PS-».«Data».«Maybe» in
theorem SELF.«$cons» {A B : Type} (f : A → «Maybe» B) (y : A) (ys : LIST A) :
    SELF f (.«Cons» y ys) = match f y with | .«Nothing» => SELF f ys | .«Just» z => .«Cons» z (SELF f ys) := by
  simp [SELF.«$is», SELF.«$simple»]"""

length :: String
length =
  """open «PS-».«Data».«List».«Types» in
theorem SELF.«$loop» {A : Type} (n : Int32) (xs : LIST A) :
    «foldableList.foldl.go» (fun n _ => n + 1) n xs = n + «foldableList.foldl.go» (fun n _ => n + 1) 0 xs := by
  induction xs generalizing n <;> grind [«foldableList.foldl.go»]
open «PS-».«Data».«List».«Types» in
theorem SELF.«$nil» {A : Type} : SELF (.«Nil» : LIST A) = 0 := by
  simp [SELF, «foldableList», «foldableList.foldl», «foldableList.foldl.go»]
open «PS-».«Data».«List».«Types» in
theorem SELF.«$cons» {A : Type} (y : A) (ys : LIST A) : SELF (.«Cons» y ys) = 1 + SELF ys := by
  simpa [SELF, «foldableList», «foldableList.foldl», «foldableList.foldl.go»] using SELF.«$loop» 1 ys"""
