-- What PureScript's libraries do in JavaScript, written in Lean, followed by Arithmetic.lean
-- and Tactics.lean. A definition here stands in for the PureScript one of that name.
--
-- All of it is trusted, except what it says as a theorem, so `test/models.js`
-- compares it with the JavaScript.
import Lean.Elab.App
import Lean.Elab.Command
import Lean.Elab.Tactic.Induction
import Lean.Meta.Tactic.Delta
set_option match.ignoreUnusedAlts true
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option Elab.async false
noncomputable section
-- Int-valued JavaScript expressions can escape the signed word domain.
-- Array lengths reach 2^32 - 1. Division by -1 also produces their negatives.
-- Keep a unique representation so structural equality works through containers.
-- Structural equality (Proof.equals) distinguishes the zeros, Eq Int does not.
inductive JSInt where
  | word (n : Int32)
  | negZero
  | wide (n : Int) (outside : (-4294967295 ≤ n ∧ n < -2147483648) ∨ (2147483648 ≤ n ∧ n ≤ 4294967295))
  deriving DecidableEq, Inhabited, Repr

namespace JSInt

def bits : JSInt → Int32
  | word n => n
  | negZero => 0
  | wide n _ => Int32.ofInt n

def toInt : JSInt → Int
  | word n => n.toInt
  | negZero => 0
  | wide n _ => n

@[simp, grind =] def toUInt32 (x : JSInt) := x.bits.toUInt32
@[simp, grind =] def ofNat (n : Nat) := word (Int32.ofNat n)
@[simp] def ofInt (n : Int) : JSInt :=
  if h : (-4294967295 ≤ n ∧ n < -2147483648) ∨ (2147483648 ≤ n ∧ n ≤ 4294967295) then
    wide n h
  else word (Int32.ofInt n)

-- Raw array metadata is unsigned. The modulus is an identity on the entire
-- JavaScript array domain and makes the embedding total on Lean lists.
def ofSize (n : Nat) := ofInt (n % 4294967296 : Nat)

instance (n : Nat) : OfNat JSInt n := ⟨ofNat n⟩
instance : Neg JSInt := ⟨fun x => word (-x.bits)⟩
instance : Add JSInt := ⟨fun x y => word (x.bits + y.bits)⟩
instance : Sub JSInt := ⟨fun x y => word (x.bits - y.bits)⟩
instance : LT JSInt := ⟨fun x y => x.toInt < y.toInt⟩
instance : LE JSInt := ⟨fun x y => x.toInt ≤ y.toInt⟩
instance (x y : JSInt) : Decidable (x < y) := inferInstanceAs (Decidable (x.toInt < y.toInt))
instance (x y : JSInt) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.toInt ≤ y.toInt))
instance : BEq JSInt := ⟨fun x y => decide (x.toInt = y.toInt)⟩

@[simp, grind =] theorem add (x y : JSInt) : x + y = word (x.bits + y.bits) := rfl
@[simp, grind =] theorem sub (x y : JSInt) : x - y = word (x.bits - y.bits) := rfl
@[simp, grind =] theorem lt (x y : JSInt) : x < y ↔ x.toInt < y.toInt := Iff.rfl
@[simp, grind =] theorem le (x y : JSInt) : x ≤ y ↔ x.toInt ≤ y.toInt := Iff.rfl
@[simp, grind =] theorem eq (x y : JSInt) : (x == y) = decide (x.toInt = y.toInt) := rfl
@[simp, grind =] theorem bits_nat (n : Nat) : (ofNat n).bits = Int32.ofNat n := rfl
@[simp, grind =] theorem int_nat (n : Nat) : (ofNat n).toInt = (Int32.ofNat n).toInt := rfl

@[simp, grind =] theorem bits_word (n : Int32) : (word n).bits = n := rfl
@[simp, grind =] theorem int_word (n : Int32) : (word n).toInt = n.toInt := rfl
@[simp, grind =] theorem bits_zero : negZero.bits = 0 := rfl
@[simp, grind =] theorem int_zero : negZero.toInt = 0 := rfl
@[simp, grind =] theorem bits_wide (n : Int) (h) : (wide n h).bits = Int32.ofInt n := rfl
@[simp, grind =] theorem int_wide (n : Int) (h) : (wide n h).toInt = n := rfl
@[simp] theorem bits_ofInt (n : Int) : (ofInt n).bits = Int32.ofInt n := by
  unfold ofInt; split <;> rfl
theorem int_ofInt {n : Int} (lo : -4294967295 ≤ n) (hi : n ≤ 4294967295) :
    (ofInt n).toInt = n := by
  unfold ofInt; split
  · rfl
  · exact Int32.toInt_ofInt_of_le (by omega) (by omega)
@[simp, grind =] theorem int_size (n : Nat) : (ofSize n).toInt = ↑(n % 4294967296) :=
  int_ofInt (by omega) (by omega)
@[simp, grind =] theorem bits_size (n : Nat) : (ofSize n).bits = Int32.ofNat n := by
  apply Int32.toInt_inj.mp
  simp [ofSize, -ofInt, Int.bmod]

@[simp, grind =] theorem num (n : Nat) : (OfNat.ofNat n : JSInt) = word (Int32.ofNat n) := rfl
@[simp, grind =] theorem neg (x : JSInt) : -x = word (-x.bits) := rfl
@[simp, grind =] theorem bits_int (x : JSInt) : x.bits.toInt = x.toInt.bmod 4294967296 := by
  cases x with
  | word n => simp
  | wide n h => simp
  | negZero => decide +kernel
theorem bounds (x : JSInt) : -4294967295 ≤ x.toInt ∧ x.toInt ≤ 4294967295 := by
  cases x with
  | word n => simp; have := Int32.le_toInt n; have := Int32.toInt_lt n; omega
  | wide n h => simp; omega
  | negZero => decide +kernel

grind_pattern bounds => x.toInt

@[grind →] theorem bits_congr {x y : JSInt} (h : x.toInt = y.toInt) : x.bits = y.bits := by
  apply Int32.toInt_inj.mp
  simp [h]

theorem word_lt (x y : Int32) : word x < word y ↔ x < y := Int32.lt_iff_toInt_lt.symm
theorem word_le (x y : Int32) : word x ≤ word y ↔ x ≤ y := Int32.le_iff_toInt_le.symm

end JSInt

namespace «PS-»
-- What a theorem says.
abbrev Proof.Law : Type := Prop
@[inline] def Proof.equals {A : Type} (x y : A) : Prop := x = y
@[inline] def Proof.holds (x : Bool) : Prop := x = true
@[inline] def Proof.implies (p q : Prop) : Prop := p → q

-- Strings are UTF-16 code units, which Lean's own strings are not.
local notation "Str" => List UInt16

-- Types

inductive Data.Maybe.Maybe (A : Type) where
  | Nothing
  | Just (value : A)
  deriving Nonempty
inductive Data.Ordering.Ordering where
  | LT | GT | EQ
  deriving Nonempty
inductive Data.List.Types.List (A : Type) where
  | Nil
  | Cons (head : A) (tail : Data.List.Types.List A)
  deriving Nonempty
attribute [grind cases] Data.Ordering.Ordering
@[ext, grind ext] structure «{no, yes}» (T0 T1 : Type) where
  no : T0
  yes : T1
  deriving Nonempty
@[ext, grind ext] structure «{after, before}» (T0 T1 : Type) where
  after : T0
  before : T1
  deriving Nonempty
@[ext, grind ext] structure «{head, tail}» (T0 T1 : Type) where
  head : T0
  tail : T1
  deriving Nonempty
@[ext, grind ext] structure «{init, last}» (T0 T1 : Type) where
  init : T0
  last : T1
  deriving Nonempty
open Data.Maybe.Maybe Data.Ordering.Ordering

-- Simplify guarded `Maybe` equalities (such as smart constructors) without splitting branches.
section
variable {A : Type} (c : Prop) [Decidable c] (e : Data.Maybe.Maybe A) (x y : A)
@[simp] theorem js.ite_else_nothing_eq_just : ((if c then e else Nothing) = Just y) ↔ (c ∧ e = Just y) := by split <;> simp [*]
@[simp] theorem js.ite_then_nothing_eq_just : ((if c then Nothing else e) = Just y) ↔ (¬c ∧ e = Just y) := by split <;> simp [*]
@[simp] theorem js.just_eq_ite_else_nothing : (Just y = (if c then e else Nothing)) ↔ (c ∧ Just y = e) := by split <;> simp [*]
@[simp] theorem js.just_eq_ite_then_nothing : (Just y = (if c then Nothing else e)) ↔ (¬c ∧ Just y = e) := by split <;> simp [*]
@[simp] theorem js.ite_else_just_eq_nothing : ((if c then e else Just x) = Nothing) ↔ (c ∧ e = Nothing) := by split <;> simp [*]
@[simp] theorem js.ite_then_just_eq_nothing : ((if c then Just x else e) = Nothing) ↔ (¬c ∧ e = Nothing) := by split <;> simp [*]
@[simp] theorem js.nothing_eq_ite_else_just : (Nothing = (if c then e else Just x)) ↔ (c ∧ Nothing = e) := by split <;> simp [*]
@[simp] theorem js.nothing_eq_ite_then_just : (Nothing = (if c then Just x else e)) ↔ (¬c ∧ Nothing = e) := by split <;> simp [*]
end

-- Numbers

-- Only bitwise conversions (including the | 0 in the runtime) wrap.
-- Beyond 2^53 JavaScript rounds before coercing the product to a word.
-- The magnitude of even the largest product fits in UInt64. Convert to
-- binary64 and back before taking the low word, then restore the sign.
def js.mulRounded (x y : JSInt) : Int32 :=
  let p := x.toInt * y.toInt
  let low := (UInt64.ofNat p.natAbs).toFloat.toUInt64.toUInt32.toInt32
  if p < 0 then -low else low
@[inline] def Data.Semiring.intAdd (x y : JSInt) := x + y
@[simp, grind =] def Data.Semiring.intMul (x y : JSInt) : JSInt :=
  .word (if -9007199254740992 ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ 9007199254740992
    then x.bits * y.bits else js.mulRounded x y)
@[inline] def Data.Semiring.numAdd (x y : Float) := x + y
@[inline] def Data.Semiring.numMul (x y : Float) := x * y
@[inline] def Data.Ring.intSub (x y : JSInt) := x - y
@[inline] def Data.Ring.numSub (x y : Float) := x - y
@[simp, grind =] def Data.EuclideanRing.intDegree (x : JSInt) : JSInt := .ofNat (min x.toInt.natAbs 2147483647)
-- For negative y the runtime negates floor(x / abs(y)). This can
-- introduce a negative zero, or cancel one carried by the dividend.
@[simp, grind =] def Data.EuclideanRing.intDiv (x y : JSInt) : JSInt :=
  if y.toInt = 0 then 0
  else
    let q := x.toInt / y.toInt
    if q = 0 ∧ ((x = .negZero) ↔ 0 < y.toInt) then .negZero else .ofInt q
@[simp, grind =] def Data.EuclideanRing.intMod (x y : JSInt) : JSInt :=
  if y.toInt = 0 then 0 else .ofInt (x.toInt % y.toInt)
@[inline] def Data.EuclideanRing.numDiv (x y : Float) := x / y
@[inline] def Data.Bounded.topInt : JSInt := 2147483647
@[inline] def Data.Bounded.bottomInt : JSInt := -2147483648
@[inline] def Data.Bounded.topChar : UInt16 := 65535
@[inline] def Data.Bounded.bottomChar : UInt16 := 0
@[simp, grind =] def Data.Int.quot (x y : JSInt) : JSInt := .word (Int32.ofInt (x.toInt.tdiv y.toInt))
@[simp, grind =] def Data.Int.rem (x y : JSInt) : JSInt :=
  if y.toInt = 0 then 0 else .word (Int32.ofInt (x.toInt.tmod y.toInt))
@[inline] def Data.Int.Bits.and (x y : JSInt) := JSInt.word (x.bits &&& y.bits)
@[inline] def Data.Int.Bits.or (x y : JSInt) := JSInt.word (x.bits ||| y.bits)
@[inline] def Data.Int.Bits.xor (x y : JSInt) := JSInt.word (x.bits ^^^ y.bits)
@[inline] def Data.Int.Bits.shl (x y : JSInt) := JSInt.word (x.bits <<< y.bits)
@[inline] def Data.Int.Bits.shr (x y : JSInt) := JSInt.word (x.bits >>> y.bits)
@[inline] def Data.Int.Bits.zshr (x y : JSInt) := JSInt.word (x.toUInt32 >>> y.toUInt32).toInt32
@[inline] def Data.Int.Bits.complement (x : JSInt) := JSInt.word (~~~x.bits)
@[simp, grind =] def Data.Int.toNumber : JSInt → Float
  | .word n => n.toFloat
  | .negZero => -0.0
  | .wide n _ => (Int64.ofInt n).toFloat
@[simp, grind =] def Data.Int.fromNumber (x : Float) : Data.Maybe.Maybe JSInt :=
  if x.toBits == (-0.0 : Float).toBits then Just .negZero
  else if x.toInt32.toFloat == x then Just (.word x.toInt32) else Nothing
@[inline] def Data.Number.nan : Float := 0.0 / 0.0
@[inline] def Data.Number.infinity : Float := 1.0 / 0.0
@[inline] def Data.Number.isNaN (x : Float) := !(x == x)
@[inline] def Data.Number.isFinite (x : Float) := x - x == 0.0
@[inline] def Data.Number.abs (x : Float) := x.abs
@[inline] def Data.Number.sqrt (x : Float) := x.sqrt
-- Numbers from 2^53 on are whole already.
def Data.Number.floor (x : Float) : Float :=
  if decide (-9007199254740992.0 ≤ x) && decide (x ≤ 9007199254740992.0) then
    (if x.toInt64.toFloat == x then x else if x.toInt64.toFloat < x then x.toInt64.toFloat else x.toInt64.toFloat - 1.0)
  else x
def Data.Number.ceil (x : Float) : Float := -Data.Number.floor (-x)
def Data.Number.trunc (x : Float) : Float := if x < 0.0 then Data.Number.ceil x else Data.Number.floor x
def Data.Number.round (x : Float) : Float :=
  if x < 0.0 && decide (-0.5 ≤ x) then -0.0
  else if 0.5 ≤ x - Data.Number.floor x then Data.Number.floor x + 1.0 else Data.Number.floor x

-- Prelude

@[inline] def Data.Unit.unit := ()
@[inline] def Partial.Unsafe.unsafePartial {A : Type} (f : Unit → A) := f ()
@[inline] def Control.Category.«identity.Control.Category.categoryFn» {A : Type} (x : A) := x
@[inline] def Control.Semigroupoid.«compose.Control.Semigroupoid.semigroupoidFn» {A B C : Type} (f : B → C) (g : A → B) := fun x => f (g x)
@[inline] def Data.HeytingAlgebra.boolConj (x y : Bool) := x && y
@[inline] def Data.HeytingAlgebra.boolDisj (x y : Bool) := x || y
@[inline] def Data.HeytingAlgebra.boolNot (x : Bool) := !x
@[inline] def Data.Eq.eqIntImpl (x y : JSInt) := x == y
@[inline] def Data.Eq.eqNumberImpl (x y : Float) := x == y
@[inline] def Data.Eq.eqBooleanImpl (x y : Bool) := decide (x = y)
@[inline] def Data.Eq.eqStringImpl (x y : Str) := decide (x = y)
@[inline] def Data.Eq.eqCharImpl (x y : UInt16) := decide (x = y)
@[simp, grind =] def Data.Eq.eqArrayImpl {A : Type} (f : A → A → Bool) (xs ys : List A) : Bool := match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => f x y && Data.Eq.eqArrayImpl f xs ys
  | _, _ => false
@[simp, grind =] theorem js.eqArray_decide {A : Type} [DecidableEq A] (xs ys : List A) :
    Data.Eq.eqArrayImpl (fun x y => decide (x = y)) xs ys = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih => cases ys <;> simp [ih]
@[simp, grind =] theorem js.eqArray_int (xs : List JSInt) :
    Data.Eq.eqArrayImpl (fun x y => decide (x.toInt = y.toInt)) xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
@[inline] def Data.Eq.«notEq.Data.Eq.eqInt» (x y : JSInt) := !(x == y)
@[inline] def Data.Eq.«notEq.Data.Eq.eqNumber» (x y : Float) := x != y
@[inline] def Data.Eq.«notEq.Data.Eq.eqBoolean» (x y : Bool) := decide (x ≠ y)
@[inline] def Data.Eq.«notEq.Data.Eq.eqString» (x y : Str) := decide (x ≠ y)
@[inline] def Data.Eq.«notEq.Data.Eq.eqChar» (x y : UInt16) := decide (x ≠ y)
@[inline] def Data.Ord.ordIntImpl {O : Type} (lt eq gt : O) (x y : JSInt) := if x < y then lt else if x == y then eq else gt
@[inline] def Data.Ord.ordNumberImpl {O : Type} (lt eq gt : O) (x y : Float) := if x < y then lt else if x == y then eq else gt
@[inline] def Data.Ord.ordStringImpl {O : Type} (lt eq gt : O) (x y : Str) := if x < y then lt else if x = y then eq else gt
@[inline] def Data.Ord.ordCharImpl {O : Type} (lt eq gt : O) (x y : UInt16) := if x < y then lt else if x = y then eq else gt
@[inline] def Data.Ord.ordBooleanImpl {O : Type} (lt eq gt : O) (x y : Bool) := if x = y then eq else if y then lt else gt
@[simp, grind =] def Data.Ord.ordArrayImpl {A : Type} (f : A → A → JSInt) (xs ys : List A) : JSInt := match xs, ys with
  | [], [] => 0
  | _ :: _, [] => -1
  | [], _ :: _ => 1
  | x :: xs, y :: ys => if f x y == 0 then Data.Ord.ordArrayImpl f xs ys else f x y
@[inline] def Data.Ord.«lessThan.Data.Ord.ordInt» (x y : JSInt) := decide (x < y)
@[inline] def Data.Ord.«lessThanOrEq.Data.Ord.ordInt» (x y : JSInt) := decide (x ≤ y)
@[inline] def Data.Ord.«greaterThan.Data.Ord.ordInt» (x y : JSInt) := decide (x > y)
@[inline] def Data.Ord.«greaterThanOrEq.Data.Ord.ordInt» (x y : JSInt) := decide (x ≥ y)
@[inline] def Data.Ord.«lessThan.Data.Ord.ordChar» (x y : UInt16) := decide (x < y)
@[inline] def Data.Ord.«lessThanOrEq.Data.Ord.ordChar» (x y : UInt16) := decide (x ≤ y)
@[inline] def Data.Ord.«greaterThan.Data.Ord.ordChar» (x y : UInt16) := decide (x > y)
@[inline] def Data.Ord.«greaterThanOrEq.Data.Ord.ordChar» (x y : UInt16) := decide (x ≥ y)
@[inline] def Data.Ord.«lessThan.Data.Ord.ordNumber» (x y : Float) := decide (x < y)
@[inline] def Data.Ord.«lessThanOrEq.Data.Ord.ordNumber» (x y : Float) := decide (x ≤ y)
-- The compiler turns these into JavaScript operators, which treat NaN and -0.0 unlike
-- the definitions in Prelude, so nothing is assumed about them there.
opaque js.numberUnclear : Float → Float → Bool
opaque js.numberNegated : Float → Float
@[simp, grind =] def Data.Ord.«greaterThan.Data.Ord.ordNumber» (x y : Float) : Bool := if x == x && y == y then decide (y < x) else js.numberUnclear x y
@[simp, grind =] def Data.Ord.«greaterThanOrEq.Data.Ord.ordNumber» (x y : Float) : Bool := if x == x && y == y then decide (y ≤ x) else js.numberUnclear x y
@[simp, grind =] def Data.Ring.«negate.Data.Ring.ringNumber» (x : Float) : Float := if x == 0.0 then js.numberNegated x else 0.0 - x
@[inline] def Data.Semigroup.concatString (x y : Str) := x ++ y
@[inline] def Data.Semigroup.concatArray {A : Type} (xs ys : List A) := xs ++ ys
@[inline] def Data.Functor.arrayMap {A B : Type} (f : A → B) (xs : List A) := xs.map f
@[inline] def Control.Apply.arrayApply {A B : Type} (fs : List (A → B)) (xs : List A) := fs.flatMap (fun f => xs.map f)
@[inline] def Control.Bind.arrayBind {A B : Type} (xs : List A) (f : A → List B) := xs.flatMap f

-- Newtypes. The compiler has checked that two types are the same but for those, and
-- doesn't explain why.

structure Prim.Coerce.Coercible (A B : Type) : Type where
  to : A → B
  back : B → A
@[simp, grind =] def js.refl (A : Type) : Prim.Coerce.Coercible A A := ⟨fun x => x, fun x => x⟩
@[simp, grind =] def js.symm {A B : Type} (s : Prim.Coerce.Coercible A B) : Prim.Coerce.Coercible B A := ⟨s.back, s.to⟩
@[simp, grind =] def js.function {A B C D : Type} (s : Prim.Coerce.Coercible A B) (t : Prim.Coerce.Coercible C D) : Prim.Coerce.Coercible (A → C) (B → D) :=
  ⟨fun f x => t.to (f (s.back x)), fun f x => t.back (f (s.to x))⟩
@[simp, grind =] def js.array {A B : Type} (s : Prim.Coerce.Coercible A B) : Prim.Coerce.Coercible (List A) (List B) := ⟨List.map s.to, List.map s.back⟩
@[simp, grind =] def Safe.Coerce.coerce {A B : Type} (s : Prim.Coerce.Coercible A B) (x : A) : B := s.to x
open Lean Meta Elab Tactic in
elab "ps_newtype" : tactic => withMainContext do
  for d in ← getLCtx do
    if let .const (.str _ "Newtype$Dict") _ := (← whnfR d.type).getAppFn then
      for back in [false, true] do
        let before ← saveState
        try
          let same ← mkAppM' (← mkProjection d.toExpr `«Coercible0») #[mkConst ``Unit.unit]
          let g ← getMainGoal
          let proof ← if back then mkAppM ``js.symm #[same] else pure same
          unless ← isDefEq (← g.getType) (← inferType proof) do throwError "another newtype"
          g.assign proof
          replaceMainGoal []
          return
        catch _ => before.restore
  throwError "no newtype"
-- Finds what the compiler didn't bother to pass.
syntax "ps_undefined" : tactic
macro_rules | `(tactic| ps_undefined) => `(tactic| first
  | exact ()
  | exact js.refl _
  | assumption
  | exact js.symm (by assumption)
  | ps_newtype
  | (refine js.function ?_ ?_ <;> ps_undefined)
  | (refine js.array ?_; ps_undefined)
  | (refine ⟨fun _ => ?_⟩; ps_undefined))

-- Arrays

@[simp, grind =] def js.maybe {A : Type} (x : Option A) : Data.Maybe.Maybe A := match x with
  | some x => Just x
  | none => Nothing
@[inline] def Data.Foldable.foldrArray {A B : Type} (f : A → B → B) (b : B) (xs : List A) := xs.foldr f b
@[inline] def Data.Foldable.foldlArray {A B : Type} (f : B → A → B) (b : B) (xs : List A) := xs.foldl f b
@[simp, grind =] def Data.FunctorWithIndex.mapWithIndexArray {A B : Type} (f : JSInt → A → B) (xs : List A) : List B := xs.mapIdx (fun i x => f (JSInt.ofSize i) x)
@[simp, grind =] def Data.Traversable.traverseArrayImpl {M : Type → Type} {A B : Type} (apply : {X Y : Type} → M (X → Y) → M X → M Y)
    (map : {X Y : Type} → (X → Y) → M X → M Y) (pure : {X : Type} → X → M X) (f : A → M B) (xs : List A) : M (List B) :=
  match h : xs with
  | [] => pure []
  | [a] => map (fun a => [a]) (f a)
  | [a, b] => apply (map (fun a b => [a, b]) (f a)) (f b)
  | [a, b, c] => apply (apply (map (fun a b c => [a, b, c]) (f a)) (f b)) (f c)
  | _ :: _ :: _ :: _ :: _ =>
    apply (map (fun xs ys => xs ++ ys) (Data.Traversable.traverseArrayImpl apply map pure f (xs.take (xs.length / 4 * 2))))
      (Data.Traversable.traverseArrayImpl apply map pure f (xs.drop (xs.length / 4 * 2)))
termination_by xs.length
decreasing_by all_goals (simp only [h, List.length_take, List.length_drop, List.length_cons]; omega)
@[simp, grind =] def Data.Array.length {A : Type} (xs : List A) : JSInt := JSInt.ofSize xs.length
@[simp, grind =] theorem js.word_add (a b : Nat) :
    Int32.ofNat (a + b) = Int32.ofNat a + Int32.ofNat b := Int32.ofNat_add a b
@[simp, grind =] theorem js.length_filter_add_not {A : Type} (p : A → Bool) (xs : List A) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega
@[simp, grind =] theorem js.length_filter_not_add {A : Type} (p : A → Bool) (xs : List A) :
    (xs.filter (fun x => !p x)).length + (xs.filter p).length = xs.length := by
  rw [Nat.add_comm]; exact js.length_filter_add_not p xs
@[simp, grind =] theorem js.length_filter_add_not_int32 {A : Type} (p : A → Bool) (xs : List A) :
    Int32.ofNat (xs.filter p).length + Int32.ofNat (xs.filter (fun x => !p x)).length = Int32.ofNat xs.length := by
  rw [← js.word_add, js.length_filter_add_not]
@[simp, grind =] theorem js.length_filter_not_add_int32 {A : Type} (p : A → Bool) (xs : List A) :
    Int32.ofNat (xs.filter (fun x => !p x)).length + Int32.ofNat (xs.filter p).length = Int32.ofNat xs.length := by
  rw [← js.word_add, js.length_filter_not_add]
@[simp, grind =] def Data.Array.index {A : Type} (xs : List A) (i : JSInt) : Data.Maybe.Maybe A := if i < 0 then Nothing else js.maybe xs[i.toInt.toNat]?
@[simp, grind =] def Data.Array.insertAt {A : Type} (i : JSInt) (x : A) (xs : List A) : Data.Maybe.Maybe (List A) :=
  if i < 0 ∨ xs.length < i.toInt.toNat then Nothing else Just (xs.take i.toInt.toNat ++ x :: xs.drop i.toInt.toNat)
@[simp, grind =] def Data.Array.deleteAt {A : Type} (i : JSInt) (xs : List A) : Data.Maybe.Maybe (List A) :=
  if i < 0 ∨ xs.length ≤ i.toInt.toNat then Nothing else Just (xs.eraseIdx i.toInt.toNat)
@[simp, grind =] def Data.Array.updateAt {A : Type} (i : JSInt) (x : A) (xs : List A) : Data.Maybe.Maybe (List A) :=
  if i < 0 ∨ xs.length ≤ i.toInt.toNat then Nothing else Just (xs.set i.toInt.toNat x)
@[simp, grind =] def Data.Array.find {A : Type} (f : A → Bool) (xs : List A) : Data.Maybe.Maybe A := js.maybe (xs.find? f)
@[simp, grind =] def Data.Array.findIndex {A : Type} (f : A → Bool) (xs : List A) : Data.Maybe.Maybe JSInt := js.maybe ((xs.findIdx? f).map JSInt.ofSize)
@[simp, grind =] def Data.Array.findLastIndex {A : Type} (f : A → Bool) (xs : List A) : Data.Maybe.Maybe JSInt :=
  js.maybe ((xs.reverse.findIdx? f).map (fun i => JSInt.ofSize (xs.length - 1 - i)))
@[simp, grind =] def Data.Array.findMap {A B : Type} (f : A → Data.Maybe.Maybe B) (xs : List A) : Data.Maybe.Maybe B := match xs with
  | [] => Nothing
  | x :: xs => match f x with
    | Just y => Just y
    | Nothing => Data.Array.findMap f xs
@[simp, grind =] def Data.Array.unconsImpl {A B : Type} (empty : Unit → B) (next : A → List A → B) (xs : List A) : B := match xs with
  | [] => empty ()
  | x :: xs => next x xs
@[simp, grind =] def Data.Array.uncons {A : Type} (xs : List A) : Data.Maybe.Maybe («{head, tail}» A (List A)) := match xs with
  | [] => Nothing
  | x :: xs => Just ⟨x, xs⟩
-- Data.Array computes length - 1 with a signed subtraction. With a
-- negative result, index fails but slice counts back from the end.
-- For a nonempty array, n is both the tail length and the raw last index.
@[simp, grind =] def js.lastFits (n : Nat) : Bool := decide (n % 4294967296 < 2147483648)
def js.initEnd (n : Nat) : Nat :=
  if js.lastFits n then n else n + 1 + (n % 4294967296) - 4294967296
@[simp, grind =] def Data.Array.init {A : Type} (xs : List A) : Data.Maybe.Maybe (List A) := match xs with
  | [] => Nothing
  | x :: tail => Just ((x :: tail).take (js.initEnd tail.length))
@[simp, grind =] def Data.Array.last {A : Type} (xs : List A) : Data.Maybe.Maybe A :=
  if js.lastFits (xs.length - 1) then js.maybe xs.getLast? else Nothing
@[simp, grind =] def Data.Array.unsnoc {A : Type} (xs : List A) : Data.Maybe.Maybe («{init, last}» (List A) A) := match xs with
  | [] => Nothing
  | x :: tail =>
    if js.lastFits tail.length then Just ⟨(x :: tail).dropLast, (x :: tail).getLast (List.cons_ne_nil x tail)⟩
    else Nothing
@[grind →] theorem js.uncons_eq_just {A : Type} {xs : List A} {r : «{head, tail}» A (List A)}
    (h : Data.Array.uncons xs = Just r) : xs = r.head :: r.tail := by
  cases xs with
  | nil => simp at h
  | cons x xs => simp at h; rw [← h]
@[grind →] theorem js.uncons_eq_nothing {A : Type} {xs : List A}
    (h : Data.Array.uncons xs = Nothing) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => simp at h
@[grind →] theorem js.unsnoc_eq_just {A : Type} {xs : List A} {r : «{init, last}» (List A) A}
    (h : Data.Array.unsnoc xs = Just r) : xs = r.init ++ [r.last] := by
  cases xs with
  | nil => simp at h
  | cons x tail =>
    simp [Data.Array.unsnoc] at h
    rcases h with ⟨_, hr⟩
    rw [← hr]
    exact (List.dropLast_concat_getLast (List.cons_ne_nil x tail)).symm
theorem js.uncons_length {A : Type} {xs : List A} {r : «{head, tail}» A (List A)}
    (h : Data.Array.uncons xs = Just r) : r.tail.length < xs.length := by
  cases xs with
  | nil => simp at h
  | cons x xs => simp [Data.Array.uncons] at h; rw [← h]; simp
theorem js.unsnoc_length {A : Type} {xs : List A} {r : «{init, last}» (List A) A}
    (h : Data.Array.unsnoc xs = Just r) : r.init.length < xs.length := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    rw [Data.Array.unsnoc] at h
    split at h <;> simp at h
    rw [← h]; simp
theorem js.init_length {A : Type} {xs init : List A}
    (h : Data.Array.init xs = Just init) : init.length < xs.length := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    simp [Data.Array.init] at h
    rw [← h]; simp [js.initEnd]; split <;> omega
@[simp, grind =] theorem js.unsnoc_snoc {A : Type} (xs : List A) (x : A) :
    Data.Array.unsnoc (xs ++ [x]) = (if js.lastFits xs.length then Just ⟨xs, x⟩ else Nothing) := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    have h1 : (y :: (ys ++ [x])).dropLast = y :: ys := by
      simpa [List.cons_append] using List.dropLast_concat (l₁ := y :: ys) (b := x)
    have h2 : (y :: (ys ++ [x])).getLast (List.cons_ne_nil y _) = x := by
      simpa [List.cons_append] using List.getLast_concat (l := y :: ys) (a := x)
    simp [Data.Array.unsnoc, h1, h2]
@[simp, grind =] theorem js.init_snoc {A : Type} (xs : List A) (x : A) :
    Data.Array.init (xs ++ [x]) = Just ((xs ++ [x]).take (js.initEnd xs.length)) := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [Data.Array.init]
@[simp, grind =] theorem js.last_snoc {A : Type} (xs : List A) (x : A) :
    Data.Array.last (xs ++ [x]) = (if js.lastFits xs.length then Just x else Nothing) := by
  simp [Data.Array.last]
@[simp, grind =] def Data.Array.range (i j : JSInt) : List JSInt :=
  if i ≤ j then (List.range ((j.toInt - i.toInt).toNat + 1)).map (fun n : Nat => if n = 0 then i else JSInt.ofInt (i.toInt + n))
  else (List.range ((i.toInt - j.toInt).toNat + 1)).map (fun n : Nat => if n = 0 then i else JSInt.ofInt (i.toInt - n))
@[simp, grind =] def Data.Array.replicate {A : Type} (n : JSInt) (x : A) : List A := List.replicate n.toInt.toNat x
@[simp, grind =] def Data.Array.slice {A : Type} (i j : JSInt) (xs : List A) : List A :=
  let at_ (k : JSInt) : Nat := if k < 0 then (xs.length + k.toInt).toNat else k.toInt.toNat
  (xs.take (at_ j)).drop (at_ i)
@[inline] def Data.Array.reverse {A : Type} (xs : List A) := xs.reverse
@[inline] def Data.Array.concat {A : Type} (xs : List (List A)) := xs.flatten
@[inline] def Data.Array.filterImpl {A : Type} (f : A → Bool) (xs : List A) := xs.filter f
@[inline] def Data.Array.zipWithImpl {A B C : Type} (f : A → B → C) (xs : List A) (ys : List B) := xs.zipWith f ys
@[inline] def Data.Array.anyImpl {A : Type} (f : A → Bool) (xs : List A) := xs.any f
@[inline] def Data.Array.allImpl {A : Type} (f : A → Bool) (xs : List A) := xs.all f
@[inline] def Data.Array.snoc {A : Type} (xs : List A) (x : A) := xs ++ [x]
@[simp, grind =] def Data.Array.partitionImpl {A : Type} (f : A → Bool) (xs : List A) : «{no, yes}» (List A) (List A) := ⟨xs.filter (fun x => !f x), xs.filter f⟩
@[simp, grind =] def Data.Array.deleteBy {A : Type} (same : A → A → Bool) (x : A) (xs : List A) : List A := match xs with
  | [] => []
  | y :: xs => if same x y then xs else y :: Data.Array.deleteBy same x xs
@[simp, grind =] def Data.Array.intersperse {A : Type} (sep : A) (xs : List A) : List A := match xs with
  | [] => []
  | [x] => [x]
  | x :: xs => x :: sep :: Data.Array.intersperse sep xs
@[simp, grind =] def Data.Array.scanl {A B : Type} (f : B → A → B) (b : B) (xs : List A) : List B := match xs with
  | [] => []
  | x :: xs => f b x :: Data.Array.scanl f (f b x) xs
@[simp, grind =] def Data.Array.scanr {A B : Type} (f : A → B → B) (b : B) (xs : List A) : List B := match xs with
  | [] => []
  | x :: xs => f x (xs.foldr f b) :: Data.Array.scanr f b xs
@[simp, grind =] def Data.Array.fromFoldableImpl {F : Type → Type} {A : Type} (foldr : {B : Type} → (A → B → B) → B → F A → B) (xs : F A) : List A :=
  foldr List.cons [] xs
@[simp, grind =] def js.groupFrom {A : Type} (same : A → A → Bool) (first : A) (xs : List A) : List A × List (List A) := match xs with
  | [] => ([], [])
  | x :: xs =>
    if same first x then (x :: (js.groupFrom same first xs).1, (js.groupFrom same first xs).2)
    else ([], (x :: (js.groupFrom same x xs).1) :: (js.groupFrom same x xs).2)
@[simp, grind =] def Data.Array.groupBy {A : Type} (same : A → A → Bool) (xs : List A) : List (List A) := match xs with
  | [] => []
  | x :: xs => (x :: (js.groupFrom same x xs).1) :: (js.groupFrom same x xs).2
-- Halves the array and merges, as the JavaScript does. The number is at least how often
-- it can be halved.
def js.mergeInto {A : Type} (first : A → A → Bool) (x : A) (rest : List A → List A) (ys : List A) : List A := match ys with
  | [] => x :: rest []
  | y :: ys => if first x y then x :: rest (y :: ys) else y :: js.mergeInto first x rest ys
def js.merge {A : Type} (first : A → A → Bool) (xs : List A) : List A → List A := match xs with
  | [] => fun ys => ys
  | x :: xs => fun ys => js.mergeInto first x (js.merge first xs) ys
def js.sortSteps {A : Type} (first : A → A → Bool) (steps : Nat) (xs : List A) : List A := match steps with
  | 0 => xs
  | steps + 1 =>
    if xs.length < 2 then xs
    else js.merge first (js.sortSteps first steps (xs.take (xs.length / 2))) (js.sortSteps first steps (xs.drop (xs.length / 2)))
def Data.Array.sortBy {A : Type} (compare : A → A → Data.Ordering.Ordering) (xs : List A) : List A :=
  js.sortSteps (fun x y => match compare x y with | GT => false | _ => true) xs.length xs
theorem js.merge_perm {A : Type} (first : A → A → Bool) (xs ys : List A) : (js.merge first xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    show (js.mergeInto first x (js.merge first xs) ys).Perm _
    induction ys with
    | nil => exact (ih []).cons x
    | cons y ys ih2 =>
      rw [js.mergeInto]; split
      · exact (ih (y :: ys)).cons x
      · exact (ih2.cons y).trans List.perm_middle.symm
theorem js.sortSteps_perm {A : Type} (first : A → A → Bool) (steps : Nat) (xs : List A) : (js.sortSteps first steps xs).Perm xs := by
  induction steps generalizing xs with
  | zero => exact List.Perm.refl _
  | succ steps ih =>
    rw [js.sortSteps]; split
    · exact List.Perm.refl _
    · exact (js.merge_perm _ _ _).trans (by simpa using (ih (xs.take (xs.length / 2))).append (ih (xs.drop (xs.length / 2))))
section
variable {A : Type} (compare : A → A → Data.Ordering.Ordering) (xs : List A)
@[simp, grind =] theorem js.sort_length : (Data.Array.sortBy compare xs).length = xs.length := (js.sortSteps_perm _ _ xs).length_eq
@[simp, grind =] theorem js.sort_any (p : A → Bool) : (Data.Array.sortBy compare xs).any p = xs.any p := by
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Data.Array.sortBy, (js.sortSteps_perm _ _ xs).mem_iff]
@[simp, grind =] theorem js.sort_all (p : A → Bool) : (Data.Array.sortBy compare xs).all p = xs.all p := by
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, Data.Array.sortBy, (js.sortSteps_perm _ _ xs).mem_iff]
end
@[simp, grind =] def Data.Array.nubByEq {A : Type} (same : A → A → Bool) (xs : List A) : List A :=
  xs.foldl (fun found x => if found.any (fun y => same y x) then found else found ++ [x]) []
@[simp, grind =] def js.nubSorted {A : Type} (compare : A → A → Data.Ordering.Ordering) (last : A) (xs : List (JSInt × A)) : List (JSInt × A) := match xs with
  | [] => []
  | x :: xs => match compare last x.2 with
    | EQ => js.nubSorted compare last xs
    | _ => x :: js.nubSorted compare x.2 xs
@[simp, grind =] def Data.Array.nubBy {A : Type} (compare : A → A → Data.Ordering.Ordering) (xs : List A) : List A :=
  match Data.Array.sortBy (fun x y => compare x.2 y.2) (xs.mapIdx (fun i x => (JSInt.ofSize i, x))) with
  | [] => []
  | x :: xs => (Data.Array.sortBy (fun x y => if x.1 < y.1 then LT else if x.1 = y.1 then EQ else GT) (x :: js.nubSorted compare x.2 (x :: xs))).map Prod.snd

-- Lists, whose library functions are written for speed.

@[simp, grind =] def Data.List.Types.listMap {A B : Type} (f : A → B) (xs : List A) : List B := match xs with
  | .Nil => .Nil
  | .Cons x xs => .Cons (f x) (Data.List.Types.listMap f xs)
@[simp, grind =] def Data.List.Types.«foldableList.foldr» {A B : Type} (f : A → B → B) (b : B) (xs : List A) : B := match xs with
  | .Nil => b
  | .Cons x xs => f x (Data.List.Types.«foldableList.foldr» f b xs)
@[simp, grind =] def Data.List.length {A : Type} (xs : Types.List A) : JSInt := match xs with
  | .Nil => 0
  | .Cons _ xs => 1 + Data.List.length xs
@[simp, grind =] def Data.List.filter {A : Type} (p : A → Bool) (xs : Types.List A) : Types.List A := match xs with
  | .Nil => .Nil
  | .Cons x xs => if p x then .Cons x (Data.List.filter p xs) else Data.List.filter p xs
@[simp, grind =] def Data.List.mapMaybe {A B : Type} (f : A → Maybe.Maybe B) (xs : Types.List A) : Types.List B := match xs with
  | .Nil => .Nil
  | .Cons x xs => match f x with
    | Nothing => Data.List.mapMaybe f xs
    | Just y => .Cons y (Data.List.mapMaybe f xs)
theorem js.filter_size {A : Type} [SizeOf A] (p : A → Bool) (xs : Data.List.Types.List A) : sizeOf (Data.List.filter p xs) ≤ sizeOf xs := by
  induction xs <;> grind [Data.List.Types.List.Cons.sizeOf_spec]
section
variable {A B C : Type}
@[simp, grind =] theorem js.listMap_id (xs : Data.List.Types.List A) :
    Data.List.Types.listMap (fun x => x) xs = xs := by
  induction xs with
  | Nil => rfl
  | Cons x xs ih => simp [ih]
@[simp, grind =] theorem js.listMap_comp (f : B → C) (g : A → B) (xs : Data.List.Types.List A) :
    Data.List.Types.listMap f (Data.List.Types.listMap g xs) = Data.List.Types.listMap (fun x => f (g x)) xs := by
  induction xs with
  | Nil => rfl
  | Cons x xs ih => simp [ih]
@[simp, grind =] theorem js.listMap_length (f : A → B) (xs : Data.List.Types.List A) :
    Data.List.length (Data.List.Types.listMap f xs) = Data.List.length xs := by
  induction xs with
  | Nil => rfl
  | Cons x xs ih => simp [ih]
@[simp, grind =] theorem js.listFilter_true (xs : Data.List.Types.List A) :
    Data.List.filter (fun _ => true) xs = xs := by
  induction xs with
  | Nil => rfl
  | Cons x xs ih => simp [ih]
@[simp, grind =] theorem js.listFilter_false (xs : Data.List.Types.List A) :
    Data.List.filter (fun _ => false) xs = .Nil := by
  induction xs with
  | Nil => rfl
  | Cons x xs ih => simp [ih]
@[simp, grind =] theorem js.listFilter_filter (p q : A → Bool) (xs : Data.List.Types.List A) :
    Data.List.filter p (Data.List.filter q xs) = Data.List.filter (fun x => q x && p x) xs := by
  induction xs with
  | Nil => rfl
  | Cons x xs ih => cases hq : q x <;> cases hp : p x <;> simp [hq, hp, ih]
@[simp, grind =] theorem js.listMapMaybe_nothing (xs : Data.List.Types.List A) :
    Data.List.mapMaybe (fun _ => (Nothing : Data.Maybe.Maybe B)) xs = .Nil := by
  induction xs with
  | Nil => rfl
  | Cons x xs ih => simp [ih]
@[simp] theorem js.listMapMaybe_just (f : A → B) (xs : Data.List.Types.List A) :
    Data.List.mapMaybe (fun x => Just (f x)) xs = Data.List.Types.listMap f xs := by
  induction xs with
  | Nil => rfl
  | Cons x xs ih => simp [ih]
end

-- Text

@[inline] def Data.Enum.toCharCode (c : UInt16) := JSInt.ofNat c.toNat
@[inline] def Data.Enum.fromCharCode (n : JSInt) := n.toUInt32.toUInt16
@[simp, grind =] def Data.String.CodeUnits.length (s : Str) : JSInt := JSInt.ofNat s.length
@[inline] def Data.String.CodeUnits.take (n : JSInt) (s : Str) := s.take n.toInt.toNat
@[inline] def Data.String.CodeUnits.drop (n : JSInt) (s : Str) := s.drop n.toInt.toNat
@[inline] def Data.String.CodeUnits.singleton (c : UInt16) := [c]
@[inline] def Data.String.CodeUnits.toCharArray (s : Str) := s
@[inline] def Data.String.CodeUnits.fromCharArray (s : Str) := s
@[inline] def Data.String.CodeUnits.slice (i j : JSInt) (s : Str) := Data.Array.slice i j s
@[inline] def Data.String.CodeUnits.charAt (i : JSInt) (s : Str) := Data.Array.index s i
@[simp, grind =] def Data.String.CodeUnits.toChar (s : Str) : Maybe.Maybe UInt16 := match s with
  | [c] => Just c
  | _ => Nothing
@[simp, grind =] def Data.String.CodeUnits.splitAt (i : JSInt) (s : Str) : «{after, before}» Str Str := ⟨s.drop i.toInt.toNat, s.take i.toInt.toNat⟩
@[simp, grind =] def Data.String.CodeUnits.countPrefix (p : UInt16 → Bool) (s : Str) : JSInt := JSInt.ofNat (s.takeWhile p).length
@[simp, grind =] def js.search (p s : Str) : Option Nat := match s with
  | [] => if p = [] then some 0 else none
  | c :: s => if p.isPrefixOf (c :: s) then some 0 else (js.search p s).map (· + 1)
@[simp, grind =] def js.searchLast (p s : Str) : Option Nat := match s with
  | [] => if p = [] then some 0 else none
  | c :: s => match js.searchLast p s with
    | some i => some (i + 1)
    | none => if p.isPrefixOf (c :: s) then some 0 else none
@[simp, grind =] def Data.String.CodeUnits.indexOf (p s : Str) : Maybe.Maybe JSInt := js.maybe ((js.search p s).map JSInt.ofNat)
@[simp, grind =] def Data.String.CodeUnits.«indexOf'» (p : Str) (start : JSInt) (s : Str) : Maybe.Maybe JSInt :=
  if start < 0 ∨ s.length < start.toInt.toNat then Nothing
  else js.maybe ((js.search p (s.drop start.toInt.toNat)).map (fun i => JSInt.ofNat (start.toInt.toNat + i)))
@[simp, grind =] def Data.String.CodeUnits.lastIndexOf (p s : Str) : Maybe.Maybe JSInt := js.maybe ((js.searchLast p s).map JSInt.ofNat)
@[simp, grind =] def Data.String.CodeUnits.«lastIndexOf'» (p : Str) (start : JSInt) (s : Str) : Maybe.Maybe JSInt :=
  js.maybe ((js.searchLast p (s.take (start.toInt.toNat + p.length))).map JSInt.ofNat)
@[simp, grind =] def js.splitFrom (p : Str) (skip : Nat) (s : Str) : List Str := match s, skip with
  | [], _ => [[]]
  | _ :: s, skip + 1 => js.splitFrom p skip s
  | c :: s, 0 =>
    if p.isPrefixOf (c :: s) then [] :: js.splitFrom p (p.length - 1) s
    else match js.splitFrom p 0 s with
      | [] => [[c]]
      | part :: parts => (c :: part) :: parts
@[simp, grind =] def Data.String.Common.split (p s : Str) : List Str := if p = [] then s.map (fun c => [c]) else js.splitFrom p 0 s
@[simp, grind =] def Data.String.Common.joinWith (sep : Str) (parts : List Str) : Str := match parts with
  | [] => []
  | [part] => part
  | part :: parts => part ++ sep ++ Data.String.Common.joinWith sep parts
@[simp, grind =] theorem js.joinWith_empty (parts : List Str) :
    Data.String.Common.joinWith [] parts = parts.flatten := by
  induction parts with
  | nil => rfl
  | cons part parts ih => cases parts <;> simp [ih]
-- A `$` in a replacement can mean something else.
opaque js.replaceSpecial : Bool → Str → Str → Str → Str
@[simp, grind =] def Data.String.Common.replace (p r s : Str) : Str :=
  if r.contains 36 then js.replaceSpecial false p r s
  else match js.search p s with
    | some i => s.take i ++ r ++ s.drop (i + p.length)
    | none => s
@[simp, grind =] def js.replaceFrom (p r : Str) (skip : Nat) (s : Str) : Str := match s, skip with
  | [], _ => []
  | _ :: s, skip + 1 => js.replaceFrom p r skip s
  | c :: s, 0 => if p.isPrefixOf (c :: s) then r ++ js.replaceFrom p r (p.length - 1) s else c :: js.replaceFrom p r 0 s
@[simp, grind =] def Data.String.Common.replaceAll (p r s : Str) : Str :=
  if r.contains 36 then js.replaceSpecial true p r s
  else if p = [] then r ++ s.flatMap (fun c => c :: r)
  else js.replaceFrom p r 0 s
@[simp, grind =] def js.isSpace (c : UInt16) : Bool :=
  (9 ≤ c && c ≤ 13) || c == 32 || c == 160 || c == 0x1680 || (0x2000 ≤ c && c ≤ 0x200A) || c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F || c == 0x3000 || c == 0xFEFF
@[simp, grind =] def Data.String.Common.trim (s : Str) : Str := ((s.dropWhile js.isSpace).reverse.dropWhile js.isSpace).reverse
theorem js.dropWhile_idem {A : Type} (p : A → Bool) (xs : List A) :
    (xs.dropWhile p).dropWhile p = xs.dropWhile p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.dropWhile_cons]
    split
    · exact ih
    · simp_all [List.dropWhile_cons]
theorem js.dropWhile_head_false {A : Type} (p : A → Bool) (xs : List A) {c : A} {rest : List A}
    (h : xs.dropWhile p = c :: rest) : p c = false := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.dropWhile_cons] at h
    cases hp : p x <;> simp [hp] at h
    · exact h.1 ▸ hp
    · exact ih h
theorem js.dropWhile_reverse_dropWhile {A : Type} (p : A → Bool) (xs : List A) :
    ((xs.dropWhile p).reverse.dropWhile p).reverse.dropWhile p = ((xs.dropWhile p).reverse.dropWhile p).reverse := by
  cases h : xs.dropWhile p with
  | nil => rfl
  | cons c rest =>
    have hc : p c = false := js.dropWhile_head_false p xs h
    have hrev : (c :: rest).reverse.dropWhile p = rest.reverse.dropWhile p ++ [c] := by
      rw [List.reverse_cons, List.dropWhile_append]
      split
      · simp [List.isEmpty_iff.mp ‹_›, hc]
      · rfl
    rw [hrev, List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons, hc]
    rfl
@[simp, grind =] theorem js.trim_trim (s : Str) :
    Data.String.Common.trim (Data.String.Common.trim s) = Data.String.Common.trim s := by
  simp only [Data.String.Common.trim]
  congr 1
  rw [js.dropWhile_reverse_dropWhile js.isSpace s, List.reverse_reverse, js.dropWhile_idem]
-- Text as whole characters, where one can take two code units.
@[simp, grind =] def js.isPair (a b : UInt16) : Bool := 0xD800 ≤ a && a ≤ 0xDBFF && 0xDC00 ≤ b && b ≤ 0xDFFF
@[simp, grind =] def js.points (s : Str) : List Str := match s with
  | [] => []
  | [a] => [[a]]
  | a :: b :: s => if js.isPair a b then [a, b] :: js.points s else [a] :: js.points (b :: s)
opaque js.pointMissing : JSInt
@[simp, grind =] def js.pointAt0 (s : Str) : JSInt := match s with
  | [] => js.pointMissing
  | [a] => JSInt.ofNat a.toNat
  | a :: b :: _ => JSInt.ofNat (if js.isPair a b then (a.toNat - 0xD800) * 0x400 + (b.toNat - 0xDC00) + 0x10000 else a.toNat)
@[simp, grind =] def Data.String.CodePoints.toCodePointArray (s : Str) : List JSInt := (js.points s).map js.pointAt0
@[inline] def Data.String.CodePoints._singleton (f : JSInt → Str) := f
@[inline] def Data.String.CodePoints._fromCodePointArray (f : JSInt → Str) (points : List JSInt) : Str := points.flatMap f
@[simp, grind =] def Data.String.CodePoints.codePointAt (i : JSInt) (s : Str) : Maybe.Maybe JSInt := Data.Array.index (Data.String.CodePoints.toCodePointArray s) i
@[simp, grind =] def Data.String.CodePoints.countPrefix (p : JSInt → Bool) (s : Str) : JSInt :=
  JSInt.ofNat ((Data.String.CodePoints.toCodePointArray s).takeWhile p).length
@[simp, grind =] def Data.String.CodePoints.length (s : Str) : JSInt := JSInt.ofNat (js.points s).length
@[simp, grind =] def Data.String.CodePoints.take (n : JSInt) (s : Str) : Str := ((js.points s).take n.toInt.toNat).flatten

@[simp, grind =] def js.digits (n : Int) : Str := (toString n).toList.map (fun c => c.toNat.toUInt16)
@[simp, grind =] def Data.Show.showIntImpl (n : JSInt) : Str := js.digits n.toInt
@[simp, grind =] def js.showControl (c : UInt16) : Str :=
  if c = 7 then [97] else if c = 8 then [98] else if c = 12 then [102] else if c = 10 then [110]
  else if c = 13 then [114] else if c = 9 then [116] else if c = 11 then [118] else js.digits c.toNat
@[simp, grind =] def Data.Show.showCharImpl (c : UInt16) : Str :=
  if c < 32 ∨ c = 127 then [39, 92] ++ js.showControl c ++ [39] else if c = 39 ∨ c = 92 then [39, 92, c, 39] else [39, c, 39]
@[simp, grind =] def js.showFrom (s : Str) : Str := match s with
  | [] => [34]
  | c :: s =>
    if c = 34 ∨ c = 92 then 92 :: c :: js.showFrom s
    else if c < 32 ∨ c = 127 then
      92 :: js.showControl c ++ (if ¬(7 ≤ c ∧ c ≤ 13) ∧ s.head?.any (fun d => decide (48 ≤ d ∧ d ≤ 57)) then [92, 38] else []) ++ js.showFrom s
    else c :: js.showFrom s
@[simp, grind =] def Data.Show.showStringImpl (s : Str) : Str := 34 :: js.showFrom s
@[simp, grind =] def Data.Show.showArrayImpl {A : Type} (f : A → Str) (xs : List A) : Str := [91] ++ Data.String.Common.joinWith [44] (xs.map f) ++ [93]
@[inline] def Data.Show.Generic.intercalate (sep : Str) (parts : List Str) := Data.String.Common.joinWith sep parts

-- Programs. Running one changes the world, and ends in a value or an exception, if it
-- ends. The type of exceptions differs because an `Aff` hands them on as they are.

opaque js.World.spec : NonemptyType.{0}
opaque js.Error.spec : NonemptyType.{0}
opaque js.Other.spec : NonemptyType.{0}
abbrev js.World : Type := js.World.spec.type
abbrev Effect.Exception.Error : Type := js.Error.spec.type
instance : Nonempty Effect.Exception.Error := js.Error.spec.property
-- JavaScript can throw anything, not only errors.
inductive js.Thrown where
  | error (e : Effect.Exception.Error)
  | other (x : js.Other.spec.type)
inductive js.Outcome (E A : Type) where
  | value (a : A) (w : js.World)
  | thrown (e : E) (w : js.World)
  | endless
structure js.Run (E A : Type) where
  run : js.World → js.Outcome E A
abbrev Effect.Effect (A : Type) : Type := js.Run js.Thrown A
abbrev Effect.Aff.Aff (A : Type) : Type := js.Run Effect.Exception.Error A
instance {E A : Type} : Nonempty (js.Run E A) := ⟨⟨fun _ => .endless⟩⟩
section
variable {E D F A B C : Type}
def js.pure (a : A) : js.Run E A := ⟨.value a⟩
def js.throw (e : E) : js.Run E A := ⟨.thrown e⟩
-- Goes on with one of two programs. Everything can be written with this, in one way
-- only, so simplifying decides which programs without conditions are the same.
def js.handle (m : js.Run E A) (f : A → js.Run D B) (g : E → js.Run D B) : js.Run D B :=
  ⟨fun w => match m.run w with
    | .value a w => (f a).run w
    | .thrown e w => (g e).run w
    | .endless => .endless⟩
def js.bind (m : js.Run E A) (f : A → js.Run E B) : js.Run E B := js.handle m f (fun e => js.throw e)
def js.catch (m : js.Run E A) (f : E → js.Run D A) : js.Run D A := js.handle m (fun a => js.pure a) f
theorem js.bind_handle (m : js.Run E A) (f : A → js.Run E B) : js.bind m f = js.handle m f (fun e => js.throw e) := rfl
theorem js.catch_handle (m : js.Run E A) (f : E → js.Run D A) : js.catch m f = js.handle m (fun a => js.pure a) f := rfl
theorem js.pure_handle (a : A) (f : A → js.Run D B) (g : E → js.Run D B) : js.handle (js.pure a) f g = f a := rfl
theorem js.throw_handle (e : E) (f : A → js.Run D B) (g : E → js.Run D B) : js.handle (js.throw e) f g = g e := rfl
theorem js.handle_same (m : js.Run E A) : js.handle m (fun a => js.pure a) (fun e => js.throw e) = m := by
  rcases m with ⟨m⟩; simp only [js.handle, js.pure, js.throw]; congr; funext w; cases m w <;> rfl
theorem js.handle_unit (m : js.Run E Unit) : js.handle m (fun _ => js.pure ()) (fun e => js.throw e) = m := js.handle_same m
theorem js.handle_handle (m : js.Run E A) (f : A → js.Run D B) (g : E → js.Run D B) (h : B → js.Run F C) (k : D → js.Run F C) :
    js.handle (js.handle m f g) h k = js.handle m (fun a => js.handle (f a) h k) (fun e => js.handle (g e) h k) := by
  rcases m with ⟨m⟩; simp only [js.handle]; congr; funext w; cases m w <;> rfl
@[simp, grind =] theorem js.pure_bind (a : A) (f : A → js.Run E B) : js.bind (js.pure a) f = f a := rfl
@[simp, grind =] theorem js.throw_bind (e : E) (f : A → js.Run E B) : js.bind (js.throw e) f = js.throw e := rfl
@[simp, grind =] theorem js.bind_pure (m : js.Run E A) : js.bind m js.pure = m := js.handle_same m
@[simp, grind =] theorem js.bind_pure' (m : js.Run E A) : js.bind m (fun a => js.pure a) = m := js.handle_same m
@[simp, grind =] theorem js.pure_catch (a : A) (f : E → js.Run D A) : js.catch (js.pure a) f = js.pure a := rfl
@[simp, grind =] theorem js.throw_catch (e : E) (f : E → js.Run D A) : js.catch (js.throw e) f = f e := rfl
@[simp, grind =] theorem js.catch_throw (m : js.Run E A) : js.catch m js.throw = m := js.handle_same m
@[simp, grind =] theorem js.catch_throw' (m : js.Run E A) : js.catch m (fun e => js.throw e) = m := js.handle_same m
-- With these, `grind` goes on for minutes when a theorem is false.
@[simp] theorem js.bind_unit (m : js.Run E Unit) : js.bind m (fun _ => js.pure ()) = m := js.handle_same m
@[simp] theorem js.bind_bind (m : js.Run E A) (f : A → js.Run E B) (g : B → js.Run E C) : js.bind (js.bind m f) g = js.bind m (fun a => js.bind (f a) g) := js.handle_handle ..
@[simp] theorem js.catch_catch (m : js.Run E A) (f : E → js.Run D A) (g : D → js.Run B A) : js.catch (js.catch m f) g = js.catch m (fun e => js.catch (f e) g) := js.handle_handle ..
end
@[inline] def Effect.pureE {A : Type} (a : A) : Effect A := js.pure a
@[inline] def Effect.bindE {A B : Type} (m : Effect A) (f : A → Effect B) : Effect B := js.bind m f
@[inline] def Effect.«functorEffect.map» {A B : Type} (f : A → B) (m : Effect A) : Effect B := js.bind m (fun a => js.pure (f a))
@[inline] def Effect.«applyEffect.apply» {A B : Type} (m : Effect (A → B)) (n : Effect A) : Effect B := js.bind m (fun f => js.bind n (fun a => js.pure (f a)))
@[inline] def Effect.Aff._pure {A : Type} (a : A) : Aff A := js.pure a
@[inline] def Effect.Aff._bind {A B : Type} (m : Aff A) (f : A → Aff B) : Aff B := js.bind m f
@[inline] def Effect.Aff._map {A B : Type} (f : A → B) (m : Aff A) : Aff B := js.bind m (fun a => js.pure (f a))
@[inline] def Effect.Aff.«applyAff.apply» {A B : Type} (m : Aff (A → B)) (n : Aff A) : Aff B := js.bind m (fun f => js.bind n (fun a => js.pure (f a)))
@[inline] def Effect.Aff._throwError {A : Type} (e : Exception.Error) : Aff A := js.throw e
@[inline] def Effect.Aff._catchError {A : Type} (m : Aff A) (f : Exception.Error → Aff A) : Aff A := js.catch m f
-- A recursion that depends on the condition can be seen to end when these are written out.
@[inline] def Control.Applicative.«when.Effect.applicativeEffect» (c : Bool) (m : Effect.Effect Unit) := if c then m else js.pure ()
@[inline] def Control.Applicative.«unless.Effect.applicativeEffect» (c : Bool) (m : Effect.Effect Unit) := if c then js.pure () else m
@[inline] def Control.Apply.«applySecond.Effect.applyEffect» {A B : Type} (m : Effect.Effect A) (n : Effect.Effect B) := js.bind m (fun _ => n)
@[inline] def Control.Applicative.«when.Effect.Aff.applicativeAff» (c : Bool) (m : Effect.Aff.Aff Unit) := if c then m else js.pure ()
@[inline] def Control.Applicative.«unless.Effect.Aff.applicativeAff» (c : Bool) (m : Effect.Aff.Aff Unit) := if c then js.pure () else m
@[inline] def Control.Apply.«applySecond.Effect.Aff.applyAff» {A B : Type} (m : Effect.Aff.Aff A) (n : Effect.Aff.Aff B) := js.bind m (fun _ => n)
-- `Aff` keeps what was thrown, and `catchException` makes an error of it.
opaque js.otherAsError : js.Other.spec.type → Effect.Exception.Error
opaque js.errorFromOther : js.Other.spec.type → Effect.Exception.Error
@[simp, grind =] def Effect.Exception.throwException {A : Type} (e : Error) : Effect A := js.throw (.error e)
@[simp, grind =] def Effect.Exception.catchException {A : Type} (f : Error → Effect A) (m : Effect A) : Effect A :=
  js.catch m (fun e => match e with | .error e => f e | .other x => f (js.errorFromOther x))
def Effect.Aff._liftEffect {A : Type} (m : Effect A) : Aff A :=
  js.catch m (fun e => match e with | .error e => js.throw e | .other x => js.throw (js.otherAsError x))
@[simp, grind =] theorem js.lift_pure {A : Type} (a : A) : Effect.Aff._liftEffect (js.pure a) = js.pure a := rfl
@[simp, grind =] theorem js.lift_throw {A : Type} (e : Effect.Exception.Error) : Effect.Aff._liftEffect (A := A) (js.throw (.error e)) = js.throw e := rfl
@[simp, grind =] theorem js.lift_bind {A B : Type} (m : Effect.Effect A) (f : A → Effect.Effect B) :
    Effect.Aff._liftEffect (js.bind m f) = js.bind (Effect.Aff._liftEffect m) (fun a => Effect.Aff._liftEffect (f a)) := by
  simp only [Effect.Aff._liftEffect, js.bind_handle, js.catch_handle, js.handle_handle, js.pure_handle, js.throw_handle]
  congr; funext e; cases e <;> rfl
@[simp, grind =] def Effect.foreachE {A : Type} (xs : List A) (f : A → Effect Unit) : Effect Unit := match xs with
  | [] => js.pure ()
  | x :: xs => js.bind (f x) (fun _ => Effect.foreachE xs f)
@[simp, grind =] def js.steps (n : Nat) (i : JSInt) (f : JSInt → Effect.Effect Unit) : Effect.Effect Unit := match n with
  | 0 => js.pure ()
  | n + 1 => js.bind (f i) (fun _ => js.steps n (JSInt.ofInt (i.toInt + 1)) f)
@[simp, grind =] def Effect.forE (low high : JSInt) (f : JSInt → Effect Unit) : Effect Unit := js.steps (high.toInt - low.toInt).toNat low f

-- Lets a program run itself again, forever if need be.
open Lean.Order
instance js.Outcome.order {E A : Type} : CCPO (js.Outcome E A) := inferInstanceAs (CCPO (FlatOrder (js.Outcome.endless : js.Outcome E A)))
instance js.Run.order {E A : Type} : CCPO (js.Run E A) where
  rel x y := x.run ⊑ y.run
  rel_refl := PartialOrder.rel_refl
  rel_trans h h' := PartialOrder.rel_trans h h'
  rel_antisymm {x y} h h' := by cases x; cases y; congr; exact PartialOrder.rel_antisymm h h'
  has_csup {c} hc := by
    have hc' : chain (fun r => c ⟨r⟩) := fun x y hx hy => hc ⟨x⟩ ⟨y⟩ hx hy
    obtain ⟨s, hs⟩ := CCPO.has_csup hc'
    exact ⟨⟨s⟩, fun x => ⟨fun h y hy => (hs x.run).mp h y.run hy, fun h => (hs x.run).mpr (fun y hy => h ⟨y⟩ hy)⟩⟩
section
universe u
variable {E D A B : Type} {X : Sort u} [PartialOrder X]
theorem js.handle_monotone (m : X → js.Run E A) (f : X → A → js.Run D B) (g : X → E → js.Run D B)
    (hm : monotone m) (hf : monotone f) (hg : monotone g) : monotone (fun x => js.handle (m x) (f x) (g x)) := by
  intro x y h w
  have same := hm x y h w
  simp only [js.handle]
  generalize (m x).run w = r at same ⊢
  generalize (m y).run w = r' at same ⊢
  cases same with
  | bot => exact .bot
  | refl => cases r with
    | value a w => exact hf x y h a w
    | thrown e w => exact hg x y h e w
    | endless => exact .refl
@[partial_fixpoint_monotone] theorem js.bind_monotone (m : X → js.Run E A) (f : X → A → js.Run E B)
    (hm : monotone m) (hf : monotone f) : monotone (fun x => js.bind (m x) (f x)) := js.handle_monotone m f _ hm hf (monotone_const _)
@[partial_fixpoint_monotone] theorem js.catch_monotone (m : X → js.Run E A) (f : X → E → js.Run D A)
    (hm : monotone m) (hf : monotone f) : monotone (fun x => js.catch (m x) (f x)) := js.handle_monotone m _ f hm (monotone_const _) hf
end
