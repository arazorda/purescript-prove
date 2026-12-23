-- What PureScript's libraries do in JavaScript, written in Lean, and the tactics that
-- proofs are made of. A definition here stands in for the PureScript one of that name.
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

-- JavaScript rounds products above 2^53 before wrapping them to 32 bits, so nothing is
-- assumed about the result there. Nor about the one quotient outside the Int range,
-- which it doesn't wrap.
opaque js.mulRounded : Int32 → Int32 → Int32
opaque js.divOverflow : Int32
opaque js.divNegZero : Int32 → Int32 → Int32
@[inline] def Data.Semiring.intAdd (x y : Int32) := x + y
@[simp, grind =] def Data.Semiring.intMul (x y : Int32) : Int32 :=
  if -9007199254740992 ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ 9007199254740992 then x * y else js.mulRounded x y
@[inline] def Data.Semiring.numAdd (x y : Float) := x + y
@[inline] def Data.Semiring.numMul (x y : Float) := x * y
@[inline] def Data.Ring.intSub (x y : Int32) := x - y
@[inline] def Data.Ring.numSub (x y : Float) := x - y
@[simp, grind =] def Data.EuclideanRing.intDegree (x : Int32) : Int32 := Int32.ofInt (min x.toInt.natAbs 2147483647)
@[simp, grind =] def Data.EuclideanRing.intDiv (x y : Int32) : Int32 :=
  if x = Int32.minValue ∧ y = -1 then js.divOverflow
  else if y < 0 ∧ x.toInt / y.toInt = 0 then js.divNegZero x y
  else Int32.ofInt (x.toInt / y.toInt)
@[simp, grind =] def Data.EuclideanRing.intMod (x y : Int32) : Int32 := if y = 0 then 0 else Int32.ofInt (x.toInt % y.toInt)
@[inline] def Data.EuclideanRing.numDiv (x y : Float) := x / y
@[inline] def Data.Bounded.topInt : Int32 := 2147483647
@[inline] def Data.Bounded.bottomInt : Int32 := -2147483648
@[inline] def Data.Bounded.topChar : UInt16 := 65535
@[inline] def Data.Bounded.bottomChar : UInt16 := 0
@[simp, grind =] def Data.Int.quot (x y : Int32) : Int32 := Int32.ofInt (x.toInt.tdiv y.toInt)
opaque js.remZero : Int32 → Int32
opaque js.remNegZero : Int32 → Int32 → Int32
@[simp, grind =] def Data.Int.rem (x y : Int32) : Int32 :=
  if y = 0 then js.remZero x
  else if x < 0 ∧ x.toInt.tmod y.toInt = 0 then js.remNegZero x y
  else Int32.ofInt (x.toInt.tmod y.toInt)
@[inline] def Data.Int.Bits.and (x y : Int32) := x &&& y
@[inline] def Data.Int.Bits.or (x y : Int32) := x ||| y
@[inline] def Data.Int.Bits.xor (x y : Int32) := x ^^^ y
@[inline] def Data.Int.Bits.shl (x y : Int32) := x <<< y
@[inline] def Data.Int.Bits.shr (x y : Int32) := x >>> y
-- Before version 6.0.2 of `integers`, this is outside the Int range if it shifts a negative
-- number by nothing.
opaque js.zshrNegative : Int32 → Int32
@[inline] def Data.Int.Bits.zshr (x y : Int32) := if x < 0 ∧ y &&& 31 = 0 then js.zshrNegative x else (x.toUInt32 >>> y.toUInt32).toInt32
@[inline] def Data.Int.Bits.complement (x : Int32) := ~~~x
-- JavaScript has two zeros, and `0 / -5` is the other one.
opaque js.zeroOf : Int32 → { x : Float // (x == 0.0) = true } := fun _ => ⟨0.0, by decide +kernel⟩
@[simp, grind =] def Data.Int.toNumber (n : Int32) : Float := if n = 0 then (js.zeroOf n).val else n.toFloat
@[simp, grind =] theorem js.zeroOf_eq (n : Int32) : ((js.zeroOf n).val == 0.0) = true := (js.zeroOf n).property
@[simp, grind =] theorem js.zeroOf_eq' (n : Int32) : ((js.zeroOf n).val == 0) = true := (js.zeroOf n).property
opaque js.fromNegZero : Int32
@[simp, grind =] def Data.Int.fromNumber (x : Float) : Data.Maybe.Maybe Int32 :=
  if x.toBits == (-0.0 : Float).toBits then Just js.fromNegZero
  else if x.toInt32.toFloat == x then Just x.toInt32 else Nothing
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

-- Division behaves as it does on ordinary integers.
theorem js.ediv_toInt (x y : Int32) (h : ¬(x = Int32.minValue ∧ y = -1)) : (Int32.ofInt (x.toInt / y.toInt)).toInt = x.toInt / y.toInt := by
  have h1 := Int32.le_toInt x
  have h2 := Int32.toInt_lt x
  have h3 := Int32.le_toInt y
  have h4 := Int32.toInt_lt y
  have key : -2^31 ≤ x.toInt / y.toInt ∧ x.toInt / y.toInt < 2^31 := by
    by_cases hy0 : y.toInt = 0
    · simp [hy0]
    by_cases hx : x.toInt = -2^31
    · have hy : y.toInt ≠ -1 := by
        intro hy; apply h
        exact ⟨Int32.toInt_inj.mp (by simpa using hx), Int32.toInt_inj.mp (by simpa using hy)⟩
      rcases Int.lt_or_gt_of_ne hy0 with hn | hp
      · have e : x.toInt / y.toInt = -(x.toInt / (-y.toInt)) := by simp [Int.ediv_neg]
        rw [e]
        have a1 : x.toInt / (-y.toInt) ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (by omega) (by omega)
        have a2 : -2^30 ≤ x.toInt / (-y.toInt) := (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
        omega
      · have a1 : x.toInt / y.toInt ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (by omega) (by omega)
        have a2 : -2^31 ≤ x.toInt / y.toInt := (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
        omega
    · have := Int.natAbs_ediv_le_natAbs x.toInt y.toInt
      omega
  exact Int32.toInt_ofInt_of_le (by simpa using key.1) (by simpa using key.2)
theorem js.div_toInt (x y : Int32) (h : ¬(x = Int32.minValue ∧ y = -1)) (h0 : ¬(y < 0 ∧ x.toInt / y.toInt = 0)) : (Data.EuclideanRing.intDiv x y).toInt = x.toInt / y.toInt := by
  rw [Data.EuclideanRing.intDiv, if_neg h, if_neg h0]; exact js.ediv_toInt x y h
theorem js.mod_toInt (x y : Int32) (h : y ≠ 0) : (Data.EuclideanRing.intMod x y).toInt = x.toInt % y.toInt := by
  have h3 := Int32.le_toInt y
  have h4 := Int32.toInt_lt y
  have hy0 : y.toInt ≠ 0 := by intro e; apply h; exact Int32.toInt_inj.mp (by simpa using e)
  have a := Int.emod_nonneg x.toInt hy0
  have b := Int.emod_lt x.toInt hy0
  rw [Data.EuclideanRing.intMod, if_neg h]; exact Int32.toInt_ofInt_of_le (by omega) (by omega)

-- Prelude

@[inline] def Data.Unit.unit := ()
@[inline] def Partial.Unsafe.unsafePartial {A : Type} (f : Unit → A) := f ()
@[inline] def Control.Category.«identity.Control.Category.categoryFn» {A : Type} (x : A) := x
@[inline] def Control.Semigroupoid.«compose.Control.Semigroupoid.semigroupoidFn» {A B C : Type} (f : B → C) (g : A → B) := fun x => f (g x)
@[inline] def Data.HeytingAlgebra.boolConj (x y : Bool) := x && y
@[inline] def Data.HeytingAlgebra.boolDisj (x y : Bool) := x || y
@[inline] def Data.HeytingAlgebra.boolNot (x : Bool) := !x
@[inline] def Data.Eq.eqIntImpl (x y : Int32) := decide (x = y)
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
@[inline] def Data.Eq.«notEq.Data.Eq.eqInt» (x y : Int32) := decide (x ≠ y)
@[inline] def Data.Eq.«notEq.Data.Eq.eqNumber» (x y : Float) := x != y
@[inline] def Data.Eq.«notEq.Data.Eq.eqBoolean» (x y : Bool) := decide (x ≠ y)
@[inline] def Data.Eq.«notEq.Data.Eq.eqString» (x y : Str) := decide (x ≠ y)
@[inline] def Data.Eq.«notEq.Data.Eq.eqChar» (x y : UInt16) := decide (x ≠ y)
@[inline] def Data.Ord.ordIntImpl {O : Type} (lt eq gt : O) (x y : Int32) := if x < y then lt else if x = y then eq else gt
@[inline] def Data.Ord.ordNumberImpl {O : Type} (lt eq gt : O) (x y : Float) := if x < y then lt else if x == y then eq else gt
@[inline] def Data.Ord.ordStringImpl {O : Type} (lt eq gt : O) (x y : Str) := if x < y then lt else if x = y then eq else gt
@[inline] def Data.Ord.ordCharImpl {O : Type} (lt eq gt : O) (x y : UInt16) := if x < y then lt else if x = y then eq else gt
@[inline] def Data.Ord.ordBooleanImpl {O : Type} (lt eq gt : O) (x y : Bool) := if x = y then eq else if y then lt else gt
@[simp, grind =] def Data.Ord.ordArrayImpl {A : Type} (f : A → A → Int32) (xs ys : List A) : Int32 := match xs, ys with
  | [], [] => 0
  | _ :: _, [] => -1
  | [], _ :: _ => 1
  | x :: xs, y :: ys => if f x y = 0 then Data.Ord.ordArrayImpl f xs ys else f x y
@[inline] def Data.Ord.«lessThan.Data.Ord.ordInt» (x y : Int32) := decide (x < y)
@[inline] def Data.Ord.«lessThanOrEq.Data.Ord.ordInt» (x y : Int32) := decide (x ≤ y)
@[inline] def Data.Ord.«greaterThan.Data.Ord.ordInt» (x y : Int32) := decide (x > y)
@[inline] def Data.Ord.«greaterThanOrEq.Data.Ord.ordInt» (x y : Int32) := decide (x ≥ y)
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
@[simp, grind =] def Data.FunctorWithIndex.mapWithIndexArray {A B : Type} (f : Int32 → A → B) (xs : List A) : List B := xs.mapIdx (fun i x => f (Int32.ofNat i) x)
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
@[simp, grind =] def Data.Array.length {A : Type} (xs : List A) : Int32 := Int32.ofNat xs.length
@[simp, grind =] theorem js.ofNat_add (a b : Nat) : Int32.ofNat (a + b) = Int32.ofNat a + Int32.ofNat b :=
  Int32.ofNat_add a b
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
  rw [← Int32.ofNat_add, js.length_filter_add_not]
@[simp, grind =] theorem js.length_filter_not_add_int32 {A : Type} (p : A → Bool) (xs : List A) :
    Int32.ofNat (xs.filter (fun x => !p x)).length + Int32.ofNat (xs.filter p).length = Int32.ofNat xs.length := by
  rw [← Int32.ofNat_add, js.length_filter_not_add]
@[simp, grind =] def Data.Array.index {A : Type} (xs : List A) (i : Int32) : Data.Maybe.Maybe A := if i < 0 then Nothing else js.maybe xs[i.toInt.toNat]?
@[simp, grind =] def Data.Array.insertAt {A : Type} (i : Int32) (x : A) (xs : List A) : Data.Maybe.Maybe (List A) :=
  if i < 0 ∨ xs.length < i.toInt.toNat then Nothing else Just (xs.take i.toInt.toNat ++ x :: xs.drop i.toInt.toNat)
@[simp, grind =] def Data.Array.deleteAt {A : Type} (i : Int32) (xs : List A) : Data.Maybe.Maybe (List A) :=
  if i < 0 ∨ xs.length ≤ i.toInt.toNat then Nothing else Just (xs.eraseIdx i.toInt.toNat)
@[simp, grind =] def Data.Array.updateAt {A : Type} (i : Int32) (x : A) (xs : List A) : Data.Maybe.Maybe (List A) :=
  if i < 0 ∨ xs.length ≤ i.toInt.toNat then Nothing else Just (xs.set i.toInt.toNat x)
@[simp, grind =] def Data.Array.find {A : Type} (f : A → Bool) (xs : List A) : Data.Maybe.Maybe A := js.maybe (xs.find? f)
@[simp, grind =] def Data.Array.findIndex {A : Type} (f : A → Bool) (xs : List A) : Data.Maybe.Maybe Int32 := js.maybe ((xs.findIdx? f).map Int32.ofNat)
@[simp, grind =] def Data.Array.findLastIndex {A : Type} (f : A → Bool) (xs : List A) : Data.Maybe.Maybe Int32 :=
  js.maybe ((xs.reverse.findIdx? f).map (fun i => Int32.ofNat (xs.length - 1 - i)))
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
@[simp, grind =] def Data.Array.init {A : Type} (xs : List A) : Data.Maybe.Maybe (List A) := match xs with
  | [] => Nothing
  | _ :: _ => Just xs.dropLast
@[simp, grind =] def Data.Array.last {A : Type} (xs : List A) : Data.Maybe.Maybe A := js.maybe xs.getLast?
@[simp, grind =] def Data.Array.unsnoc {A : Type} (xs : List A) : Data.Maybe.Maybe («{init, last}» (List A) A) := match xs with
  | [] => Nothing
  | x :: xs => Just ⟨(x :: xs).dropLast, (x :: xs).getLast (List.cons_ne_nil x xs)⟩
theorem js.uncons_length {A : Type} {xs : List A} {r : «{head, tail}» A (List A)}
    (h : Data.Array.uncons xs = Just r) : r.tail.length < xs.length := by
  cases xs with
  | nil => simp at h
  | cons x xs => simp [Data.Array.uncons] at h; rw [← h]; simp
theorem js.unsnoc_length {A : Type} {xs : List A} {r : «{init, last}» (List A) A}
    (h : Data.Array.unsnoc xs = Just r) : r.init.length < xs.length := by
  cases xs with
  | nil => simp at h
  | cons x xs => simp [Data.Array.unsnoc] at h; rw [← h]; simp
theorem js.init_length {A : Type} {xs init : List A}
    (h : Data.Array.init xs = Just init) : init.length < xs.length := by
  cases xs with
  | nil => simp at h
  | cons x xs => simp [Data.Array.init] at h; rw [← h]; simp
@[simp, grind =] theorem js.unsnoc_snoc {A : Type} (xs : List A) (x : A) :
    Data.Array.unsnoc (xs ++ [x]) = Just ⟨xs, x⟩ := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    have h1 : (y :: (ys ++ [x])).dropLast = y :: ys := by
      simpa [List.cons_append] using List.dropLast_concat (l₁ := y :: ys) (b := x)
    have h2 : (y :: (ys ++ [x])).getLast (List.cons_ne_nil y _) = x := by
      simpa [List.cons_append] using List.getLast_concat (l := y :: ys) (a := x)
    simp [Data.Array.unsnoc, h1, h2]
@[simp, grind =] theorem js.init_snoc {A : Type} (xs : List A) (x : A) :
    Data.Array.init (xs ++ [x]) = Just xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    have h1 : (y :: (ys ++ [x])).dropLast = y :: ys := by
      simpa [List.cons_append] using List.dropLast_concat (l₁ := y :: ys) (b := x)
    simp [Data.Array.init, h1]
@[simp, grind =] theorem js.last_snoc {A : Type} (xs : List A) (x : A) :
    Data.Array.last (xs ++ [x]) = Just x := by
  simp [Data.Array.last]
@[simp, grind =] def Data.Array.range (i j : Int32) : List Int32 :=
  if i ≤ j then (List.range ((j.toInt - i.toInt).toNat + 1)).map (fun n : Nat => Int32.ofInt (i.toInt + n))
  else (List.range ((i.toInt - j.toInt).toNat + 1)).map (fun n : Nat => Int32.ofInt (i.toInt - n))
@[simp, grind =] def Data.Array.replicate {A : Type} (n : Int32) (x : A) : List A := List.replicate n.toInt.toNat x
@[simp, grind =] def Data.Array.slice {A : Type} (i j : Int32) (xs : List A) : List A :=
  let at_ (k : Int32) : Nat := if k < 0 then (xs.length + k.toInt).toNat else k.toInt.toNat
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
@[simp, grind =] def js.nubSorted {A : Type} (compare : A → A → Data.Ordering.Ordering) (last : A) (xs : List (Int32 × A)) : List (Int32 × A) := match xs with
  | [] => []
  | x :: xs => match compare last x.2 with
    | EQ => js.nubSorted compare last xs
    | _ => x :: js.nubSorted compare x.2 xs
@[simp, grind =] def Data.Array.nubBy {A : Type} (compare : A → A → Data.Ordering.Ordering) (xs : List A) : List A :=
  match Data.Array.sortBy (fun x y => compare x.2 y.2) (xs.mapIdx (fun i x => (Int32.ofNat i, x))) with
  | [] => []
  | x :: xs => (Data.Array.sortBy (fun x y => if x.1 < y.1 then LT else if x.1 = y.1 then EQ else GT) (x :: js.nubSorted compare x.2 (x :: xs))).map Prod.snd

-- Lists, whose library functions are written for speed.

@[simp, grind =] def Data.List.Types.listMap {A B : Type} (f : A → B) (xs : List A) : List B := match xs with
  | .Nil => .Nil
  | .Cons x xs => .Cons (f x) (Data.List.Types.listMap f xs)
@[simp, grind =] def Data.List.Types.«foldableList.foldr» {A B : Type} (f : A → B → B) (b : B) (xs : List A) : B := match xs with
  | .Nil => b
  | .Cons x xs => f x (Data.List.Types.«foldableList.foldr» f b xs)
@[simp, grind =] def Data.List.length {A : Type} (xs : Types.List A) : Int32 := match xs with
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

@[inline] def Data.Enum.toCharCode (c : UInt16) := Int32.ofNat c.toNat
@[inline] def Data.Enum.fromCharCode (n : Int32) := n.toUInt32.toUInt16
@[simp, grind =] def Data.String.CodeUnits.length (s : Str) : Int32 := Int32.ofNat s.length
@[inline] def Data.String.CodeUnits.take (n : Int32) (s : Str) := s.take n.toInt.toNat
@[inline] def Data.String.CodeUnits.drop (n : Int32) (s : Str) := s.drop n.toInt.toNat
@[inline] def Data.String.CodeUnits.singleton (c : UInt16) := [c]
@[inline] def Data.String.CodeUnits.toCharArray (s : Str) := s
@[inline] def Data.String.CodeUnits.fromCharArray (s : Str) := s
@[inline] def Data.String.CodeUnits.slice (i j : Int32) (s : Str) := Data.Array.slice i j s
@[inline] def Data.String.CodeUnits.charAt (i : Int32) (s : Str) := Data.Array.index s i
@[simp, grind =] def Data.String.CodeUnits.toChar (s : Str) : Maybe.Maybe UInt16 := match s with
  | [c] => Just c
  | _ => Nothing
@[simp, grind =] def Data.String.CodeUnits.splitAt (i : Int32) (s : Str) : «{after, before}» Str Str := ⟨s.drop i.toInt.toNat, s.take i.toInt.toNat⟩
@[simp, grind =] def Data.String.CodeUnits.countPrefix (p : UInt16 → Bool) (s : Str) : Int32 := Int32.ofNat (s.takeWhile p).length
@[simp, grind =] def js.search (p s : Str) : Option Nat := match s with
  | [] => if p = [] then some 0 else none
  | c :: s => if p.isPrefixOf (c :: s) then some 0 else (js.search p s).map (· + 1)
@[simp, grind =] def js.searchLast (p s : Str) : Option Nat := match s with
  | [] => if p = [] then some 0 else none
  | c :: s => match js.searchLast p s with
    | some i => some (i + 1)
    | none => if p.isPrefixOf (c :: s) then some 0 else none
@[simp, grind =] def Data.String.CodeUnits.indexOf (p s : Str) : Maybe.Maybe Int32 := js.maybe ((js.search p s).map Int32.ofNat)
@[simp, grind =] def Data.String.CodeUnits.«indexOf'» (p : Str) (start : Int32) (s : Str) : Maybe.Maybe Int32 :=
  if start < 0 ∨ s.length < start.toInt.toNat then Nothing
  else js.maybe ((js.search p (s.drop start.toInt.toNat)).map (fun i => Int32.ofNat (start.toInt.toNat + i)))
@[simp, grind =] def Data.String.CodeUnits.lastIndexOf (p s : Str) : Maybe.Maybe Int32 := js.maybe ((js.searchLast p s).map Int32.ofNat)
@[simp, grind =] def Data.String.CodeUnits.«lastIndexOf'» (p : Str) (start : Int32) (s : Str) : Maybe.Maybe Int32 :=
  js.maybe ((js.searchLast p (s.take (start.toInt.toNat + p.length))).map Int32.ofNat)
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
opaque js.pointMissing : Int32
@[simp, grind =] def js.pointAt0 (s : Str) : Int32 := match s with
  | [] => js.pointMissing
  | [a] => Int32.ofNat a.toNat
  | a :: b :: _ => Int32.ofNat (if js.isPair a b then (a.toNat - 0xD800) * 0x400 + (b.toNat - 0xDC00) + 0x10000 else a.toNat)
@[simp, grind =] def Data.String.CodePoints.toCodePointArray (s : Str) : List Int32 := (js.points s).map js.pointAt0
@[inline] def Data.String.CodePoints._singleton (f : Int32 → Str) := f
@[inline] def Data.String.CodePoints._fromCodePointArray (f : Int32 → Str) (points : List Int32) : Str := points.flatMap f
@[simp, grind =] def Data.String.CodePoints.codePointAt (i : Int32) (s : Str) : Maybe.Maybe Int32 := Data.Array.index (Data.String.CodePoints.toCodePointArray s) i
@[simp, grind =] def Data.String.CodePoints.countPrefix (p : Int32 → Bool) (s : Str) : Int32 :=
  Int32.ofNat ((Data.String.CodePoints.toCodePointArray s).takeWhile p).length
@[simp, grind =] def Data.String.CodePoints.length (s : Str) : Int32 := Int32.ofNat (js.points s).length
@[simp, grind =] def Data.String.CodePoints.take (n : Int32) (s : Str) : Str := ((js.points s).take n.toInt.toNat).flatten

@[simp, grind =] def js.digits (n : Int) : Str := (toString n).toList.map (fun c => c.toNat.toUInt16)
@[simp, grind =] def Data.Show.showIntImpl (n : Int32) : Str := js.digits n.toInt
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
@[simp, grind =] def js.steps (n : Nat) (i : Int32) (f : Int32 → Effect.Effect Unit) : Effect.Effect Unit := match n with
  | 0 => js.pure ()
  | n + 1 => js.bind (f i) (fun _ => js.steps n (i + 1) f)
@[simp, grind =] def Effect.forE (low high : Int32) (f : Int32 → Effect Unit) : Effect Unit := js.steps (high.toInt - low.toInt).toNat low f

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

-- Commands and terms

open Lean Meta Elab Command Term Tactic

def js.isOurs (name : Name) : Bool := name.getRoot == `«PS-»

-- Keeps the first of its parts that Lean accepts. It stops early at an error that isn't
-- about whether a recursion ends.
declare_syntax_cat ps_part
syntax "ps_or " command* : ps_part
elab "ps_first " parts:ps_part* "ps_end" : command => do
  let before ← get
  for part in parts do
    let `(ps_part| ps_or $cs*) := part | throwUnsupportedSyntax
    set { before with messages := {} }
    cs.forM elabCommand
    let errors ← (← get).messages.toList.filterMapM fun m => do if m.severity == .error then return some (← m.data.toString) else return none
    unless errors.any fun e => ["terminat", "recursion", "monotone"].any fun word => (e.splitOn word).length > 1 do break
  modify fun after => { after with messages := before.messages ++ after.messages }

-- Declares that a type has a value, if that can be seen.
elab "ps_nonempty " names:ident* : command => do
  let before ← get
  let names : Array Term := names.map (⟨·.raw⟩)
  elabCommand (← `(deriving instance Nonempty for $names,*))
  if (← get).messages.hasErrors then set before

-- Writes out what is marked with `inline`, and picks a type wherever one was left open.
-- PureScript only allows that where it makes no difference.
syntax (name := js.any) "ps_any% " term : term
@[term_elab js.any] def js.elabAny : TermElab := fun stx expected => do
  let e ← elabTermEnsuringType stx[1] expected
  synthesizeSyntheticMVarsNoPostponing
  for m in ← getMVars e do
    unless ← m.isAssigned do
      forallTelescopeReducing (← m.getType) fun xs t => do
        if t.isSort then m.assign (← mkLambdaFVars xs (mkConst ``Unit))
  let env ← getEnv
  -- Lean marks the functions it makes for matches as well.
  Core.betaReduce (← deltaExpand (← instantiateMVars e) fun n => js.isOurs n && Compiler.hasInlineAttribute env n && !isMatcherCore env n)

-- A class member of the given instance. The instance says which types are meant, where the
-- expected type could show a newtype instead of what's in it.
elab "ps_member% " d:term:max label:ident : term => do
  let dict ← instantiateMVars (← elabTerm d none)
  let member ← mkProjection dict label.getId
  -- Writes out one that only calls something else.
  let field ← match ← unfoldDefinition? dict with
    | some known => whnfCore ((← unfoldDefinition? (← mkProjection known label.getId)).getD member)
    | none => pure member
  let isCall ← match field.getLambdaBody.getAppFn with
    | .const name _ => pure (name != ``ite && !(← isMatcher name))
    | _ => pure false
  return (← elabAppArgs (if isCall then field else member) #[] #[] none false false).headBeta

-- Tactics

-- Some value of a type, for a function from JavaScript.
macro "ps_some" : tactic => `(tactic| first
  | exact Classical.ofNonempty
  | (intros; first | assumption | exact Classical.ofNonempty)
  | fail "This is foreign code, and its type promises more than can be taken on trust")

-- Closes an equation without variables by computing both sides.
elab "ps_same" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some (_, a, b) := goal.eq? | throwError "not an equation"
  if goal.hasFVar || goal.hasMVar then throwError "not closed"
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b) do throwError "not the same"
  closeMainGoal `ps_same (← mkEqRefl a)

elab "ps_closed" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if goal.hasFVar || goal.hasMVar then throwError "not closed"

-- Unlike `first`, this survives running out of steps.
elab "ps_quietly " t:tacticSeq : tactic => do
  let before ← saveState
  tryCatchRuntimeEx (Core.withCurrHeartbeats (evalTactic t)) fun _ => do
    before.restore
    throwError "failed"

-- Lean keeps recursion on anything but a part of an argument from being written out.
def js.isLoop (name : Name) : MetaM Bool := return js.isOurs name && (← getReducibilityStatus name) == .irreducible

-- What writes out the loops in an expression, and the loops in those.
partial def js.loops (found : Array Name) (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  e.getUsedConstants.foldlM (init := found) fun found name => do
    let plain := name.str "$plain"
    if found.contains name || found.contains plain || !(← js.isLoop name) then return found
    match env.find? plain with
      | some info => js.loops (found.push plain) info.type
      | none => return found.push name

-- Writes out the loops in the goal, over and over.
elab "ps_unfold" : tactic => withMainContext do
  let loops ← js.loops #[] (← instantiateMVars (← getMainTarget))
  if loops.isEmpty then throwError "no loop in the goal"
  let lemmas ← loops.mapM fun name => `(Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ name)):ident)
  evalTactic (← `(tactic| simp_all [$lemmas,*]))

-- Finds a loop in the goal, or a function that was local, and does an induction that
-- follows its recursion. What it starts with (`go Nil xs`) is replaced by anything first,
-- because it changes on the way.
elab "ps_loop" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let wasLocal : Name → Bool | .str _ s => s.contains '.' | _ => false
  let names ← goal.getUsedConstants.filterM fun n => return js.isOurs n && (wasLocal n || (← js.isLoop n))
  let some call := goal.find? fun e => !e.hasLooseBVars && e.getAppNumArgs > 0 && names.contains (e.getAppFn.constName?.getD .anonymous)
    | throwError "no loop in the goal"
  let name := call.getAppFn.constName!
  let some info ← getFunIndInfo? (cases := false) (unfolding := false) name | throwError "no induction for the loop"
  let given := call.getAppArgs
  let explicit := (← getFunInfo call.getAppFn).paramInfo.map (·.isExplicit)
  let mut g ← getMainGoal
  let mut args : Array Term := #[]
  for i in [0:given.size] do
    if info.params[i]?.any (· matches .target) && !given[i]!.isFVar then
      let x := Name.mkSimple s!"loop{i}"
      let (_, g') ← g.generalize #[{ expr := given[i]!, xName? := some x }]
      g := g'
      args := args.push (mkIdent x)
    else if explicit[i]?.getD true then
      args := args.push (← g.withContext (PrettyPrinter.delab given[i]!))
  replaceMainGoal [g]
  evalTactic (← `(tactic| fun_induction $(mkIdent (`_root_ ++ name)) $args*))

-- Writes out loops for as long as there are any. A hundred rounds take a few percent of the
-- steps that it gets, so what runs out of them most likely goes on forever.
elab "ps_compute" : tactic =>
  withTheReader Core.Context (fun context => { context with maxHeartbeats := context.maxHeartbeats / 4 }) do
    evalTactic (← `(tactic| ps_quietly ((try simp_all); (repeat ps_unfold); first | done | ps_same | grind)))

-- Splits small bounded `Int` / `Char` ranges and finite equality disjunctions automatically.
def js.int32_cases (lo : Int) : Nat → (Int32 → Prop) → Prop
  | 0, _ => True
  | n + 1, P => P (Int32.ofInt lo) ∧ js.int32_cases (lo + 1) n P

theorem js.int32_by_cases (x : Int32) (lo : Int) (n : Nat)
    (hlo : lo ≤ x.toInt) (hhi : x.toInt < lo + n)
    {P : Int32 → Prop} (hall : js.int32_cases lo n P) : P x := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    rcases hall with ⟨h0, hrest⟩
    by_cases h : x.toInt = lo
    · have heq : x = Int32.ofInt lo := by
        apply Int32.toInt_inj.mp
        have := Int32.le_toInt x
        have := Int32.toInt_lt x
        rw [Int32.toInt_ofInt_of_le] <;> omega
      rwa [heq]
    · exact ih (lo + 1) (by omega) (by omega) hrest

def js.uint16_cases (lo : Nat) : Nat → (UInt16 → Prop) → Prop
  | 0, _ => True
  | n + 1, P => P (UInt16.ofNat lo) ∧ js.uint16_cases (lo + 1) n P

theorem js.uint16_by_cases (x : UInt16) (lo n : Nat)
    (hlo : lo ≤ x.toNat) (hhi : x.toNat < lo + n)
    {P : UInt16 → Prop} (hall : js.uint16_cases lo n P) : P x := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    rcases hall with ⟨h0, hrest⟩
    by_cases h : x.toNat = lo
    · have heq : x = UInt16.ofNat lo := by rw [← h, UInt16.ofNat_toNat]
      rwa [heq]
    · exact ih (lo + 1) (by omega) (by omega) hrest

section Bounded
open Lean Meta Elab Tactic

private def maxBoundedCases : Nat := 64

private def parseInt32Lit (e : Expr) : MetaM (Option Int) := do
  if e.hasFVar || e.hasMVar then return none
  try
    let toInt ← mkAppM ``Int32.toInt #[e]
    let reduced ← withTransparency .all (whnf toInt)
    if reduced.isAppOfArity ``Int.ofNat 1 then
      let arg ← withTransparency .all (whnf (reduced.getArg! 0))
      if let some n := arg.rawNatLit? then return some (Int.ofNat n)
    if reduced.isAppOfArity ``Int.negSucc 1 then
      let arg ← withTransparency .all (whnf (reduced.getArg! 0))
      if let some n := arg.rawNatLit? then return some (Int.negSucc n)
    return none
  catch _ => return none

private def parseUInt16Lit (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  try
    let toNat ← mkAppM ``UInt16.toNat #[e]
    let reduced ← withTransparency .all (whnf toNat)
    return reduced.rawNatLit?
  catch _ => return none

private def updateBound (m : Std.HashMap FVarId (Option Int × Option Int)) (v : FVarId)
    (lo? hi? : Option Int) : Std.HashMap FVarId (Option Int × Option Int) :=
  let (oldLo, oldHi) := m.getD v (none, none)
  let newLo := match oldLo, lo? with
    | some a, some b => some (max a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  let newHi := match oldHi, hi? with
    | some a, some b => some (min a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  m.insert v (newLo, newHi)

private def extractBound (parseLit : Expr → MetaM (Option Int)) (tyName : Name) (prop : Expr)
    (m : Std.HashMap FVarId (Option Int × Option Int)) : MetaM (Std.HashMap FVarId (Option Int × Option Int)) := do
  let prop ← whnfR prop
  let isTy (e : Expr) : MetaM Bool := do
    return (← whnfR (← inferType e)).isConstOf tyName
  let addRel (op : Name) (lhs rhs : Expr) (neg : Bool) : MetaM (Std.HashMap FVarId (Option Int × Option Int)) := do
    let (isLt, a, b) ← match op with
      | ``LT.lt => pure (if neg then (false, rhs, lhs) else (true, lhs, rhs))
      | ``LE.le => pure (if neg then (true, rhs, lhs) else (false, lhs, rhs))
      | ``GT.gt => pure (if neg then (false, lhs, rhs) else (true, rhs, lhs))
      | ``GE.ge => pure (if neg then (true, lhs, rhs) else (false, rhs, lhs))
      | _ => return m
    let a ← whnfR a
    let b ← whnfR b
    if a.isFVar && (← isTy a) then
      if let some k ← parseLit b then
        return updateBound m a.fvarId! none (some (if isLt then k - 1 else k))
    if b.isFVar && (← isTy b) then
      if let some k ← parseLit a then
        return updateBound m b.fvarId! (some (if isLt then k + 1 else k)) none
    return m
  if prop.isAppOfArity ``Not 1 then
    let inner ← whnfR (prop.getArg! 0)
    if inner.getAppNumArgs == 4 then
      let fn := inner.getAppFn.constName?.getD .anonymous
      return ← addRel fn (inner.getArg! 2) (inner.getArg! 3) true
    return m
  if prop.isAppOfArity ``Eq 3 then
    let a ← whnfR (prop.getArg! 1)
    let b ← whnfR (prop.getArg! 2)
    if a.isFVar && (← isTy a) then
      if let some k ← parseLit b then return updateBound m a.fvarId! (some k) (some k)
    if b.isFVar && (← isTy b) then
      if let some k ← parseLit a then return updateBound m b.fvarId! (some k) (some k)
    return m
  if prop.getAppNumArgs == 4 then
    let fn := prop.getAppFn.constName?.getD .anonymous
    return ← addRel fn (prop.getArg! 2) (prop.getArg! 3) false
  return m

private partial def collectConjuncts (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``And 2 then
    let acc ← collectConjuncts (e.getArg! 0) acc
    collectConjuncts (e.getArg! 1) acc
  else
    return acc.push e

private partial def finiteOrCost (e : Expr) : MetaM (Option Nat) := do
  let e ← whnfR e
  if e.isAppOfArity ``Or 2 then
    let some l ← finiteOrCost (e.getArg! 0) | return none
    let some r ← finiteOrCost (e.getArg! 1) | return none
    return some (l + r)
  if e.isAppOfArity ``And 2 then
    let parts ← collectConjuncts e
    let mut im : Std.HashMap FVarId (Option Int × Option Int) := {}
    let mut cm : Std.HashMap FVarId (Option Int × Option Int) := {}
    for p in parts do
      im ← extractBound parseInt32Lit ``Int32 p im
      cm ← extractBound (fun x => return (← parseUInt16Lit x).map Int.ofNat) ``UInt16 p cm
    let mut best : Option Nat := none
    for (_, (lo?, hi?)) in im.toList do
      if let (some lo, some hi) := (lo?, hi?) then
        let lo' := max lo (-2147483648)
        let hi' := min hi 2147483647
        let cnt := if hi' < lo' then 0 else (hi' - lo' + 1).toNat
        if cnt ≤ maxBoundedCases && (best.isNone || cnt < best.get!) then best := some (max cnt 1)
    for (_, (lo?, hi?)) in cm.toList do
      if let (some lo, some hi) := (lo?, hi?) then
        let lo' := max lo 0
        let hi' := min hi 65535
        let cnt := if hi' < lo' then 0 else (hi' - lo' + 1).toNat
        if cnt ≤ maxBoundedCases && (best.isNone || cnt < best.get!) then best := some (max cnt 1)
    return best
  if e.isAppOfArity ``Eq 3 then
    let a ← whnfR (e.getArg! 1)
    let b ← whnfR (e.getArg! 2)
    if a.isFVar && !b.hasFVar then return some 1
    if b.isFVar && !a.hasFVar then return some 1
  return none

private def closeLeaf : TacticM Unit := do
  evalTactic (← `(tactic| first
    | ps_same
    | grind
    | decide +kernel
    | (simp_all <;> grind)
    | ps_compute))

private partial def splitBounded (budgetRef : IO.Ref Nat) : TacticM Unit := do
  if (← budgetRef.get) == 0 then throwError "bounded case budget exceeded"
  try evalTactic (← `(tactic| simp only [
    Proof.implies, Proof.holds, Proof.equals,
    Data.HeytingAlgebra.boolConj, Data.HeytingAlgebra.boolDisj, Data.HeytingAlgebra.boolNot,
    Data.Eq.eqIntImpl, Data.Eq.eqCharImpl, Data.Eq.eqBooleanImpl, Data.Eq.eqStringImpl,
    Data.Eq.«notEq.Data.Eq.eqInt», Data.Eq.«notEq.Data.Eq.eqChar»,
    Data.Ord.«lessThan.Data.Ord.ordInt», Data.Ord.«lessThanOrEq.Data.Ord.ordInt»,
    Data.Ord.«greaterThan.Data.Ord.ordInt», Data.Ord.«greaterThanOrEq.Data.Ord.ordInt»,
    Data.Ord.«lessThan.Data.Ord.ordChar», Data.Ord.«lessThanOrEq.Data.Ord.ordChar»,
    Data.Ord.«greaterThan.Data.Ord.ordChar», Data.Ord.«greaterThanOrEq.Data.Ord.ordChar»,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at *)) catch _ => pure ()
  try evalTactic (← `(tactic| repeat intro)) catch _ => pure ()
  let mut splitAnd := true
  while splitAnd do
    splitAnd := false
    let found? ← withMainContext do
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if (← whnfR decl.type).isAppOfArity ``And 2 then
          return some decl.fvarId
      return none
    if let some fv := found? then
      let g ← getMainGoal
      let #[sg] ← g.cases fv | throwError "expected single And subgoal"
      setGoals [sg.mvarId]
      splitAnd := true
  let remaining ← budgetRef.get
  let bestOr ← withMainContext do
    let mut best : Option (FVarId × Nat) := none
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← whnfR decl.type).isAppOfArity ``Or 2 then
        if let some cost ← finiteOrCost decl.type then
          if cost ≤ remaining && (best.isNone || cost < best.get!.2) then
            best := some (decl.fvarId, cost)
    return best
  if let some (fvarId, _) := bestOr then
    let g ← getMainGoal
    let subgoals ← g.cases fvarId
    for sg in subgoals do
      setGoals [sg.mvarId]
      let rem ← budgetRef.get
      if rem == 0 then throwError "bounded case budget exceeded"
      try
        closeLeaf
        budgetRef.modify (· - 1)
      catch _ =>
        splitBounded budgetRef
    setGoals []
    return
  let best ← withMainContext do
    let mut intBounds : Std.HashMap FVarId (Option Int × Option Int) := {}
    let mut charBounds : Std.HashMap FVarId (Option Int × Option Int) := {}
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← whnfR decl.type
      if ty.isConstOf ``UInt16 then
        charBounds := updateBound charBounds decl.fvarId (some 0) none
      intBounds ← extractBound parseInt32Lit ``Int32 decl.type intBounds
      charBounds ← extractBound (fun e => return (← parseUInt16Lit e).map Int.ofNat) ``UInt16 decl.type charBounds
    let mut res : Option (Bool × FVarId × Int × Nat) := none
    for (fv, (lo?, hi?)) in intBounds.toList do
      if let (some lo, some hi) := (lo?, hi?) then
        let lo' := max lo (-2147483648)
        let hi' := min hi 2147483647
        let cnt := if hi' < lo' then 0 else (hi' - lo' + 1).toNat
        if cnt ≤ remaining && (res.isNone || cnt < res.get!.2.2.2) then
          res := some (false, fv, lo', cnt)
    for (fv, (lo?, hi?)) in charBounds.toList do
      if let (some lo, some hi) := (lo?, hi?) then
        let lo' := max lo 0
        let hi' := min hi 65535
        let cnt := if hi' < lo' then 0 else (hi' - lo' + 1).toNat
        if cnt ≤ remaining && (res.isNone || cnt < res.get!.2.2.2) then
          res := some (true, fv, lo', cnt)
    return res
  let some (isChar, fv, lo, cnt) := best | throwError "no small bounded integer variable"
  let gAll ← withMainContext do
    let xExpr := mkFVar fv
    let g ← getMainGoal
    let proveAux (prop : Expr) : TacticM Expr := do
      let m ← mkFreshExprMVar prop
      let saved ← getGoals
      setGoals [m.mvarId!]
      try
        evalTactic (← `(tactic| first | grind | omega | (simp_all <;> omega)))
        if !(← getGoals).isEmpty then throwError "aux not closed"
      finally
        setGoals saved
      instantiateMVars m
    let (lemmaName, loExpr, hloProof, hhiProof) ← if !isChar then do
      let loExpr := toExpr lo
      let nExpr := toExpr cnt
      let xToInt ← mkAppM ``Int32.toInt #[xExpr]
      let hloProp ← mkAppM ``LE.le #[loExpr, xToInt]
      let hiBound ← mkAppM ``HAdd.hAdd #[loExpr, ← mkAppM ``Int.ofNat #[nExpr]]
      let hhiProp ← mkAppM ``LT.lt #[xToInt, hiBound]
      pure (``js.int32_by_cases, loExpr, ← proveAux hloProp, ← proveAux hhiProp)
    else do
      let loNat := lo.toNat
      let loExpr := toExpr loNat
      let nExpr := toExpr cnt
      let xToNat ← mkAppM ``UInt16.toNat #[xExpr]
      let hloProp ← mkAppM ``LE.le #[loExpr, xToNat]
      let hiBound ← mkAppM ``HAdd.hAdd #[loExpr, nExpr]
      let hhiProp ← mkAppM ``LT.lt #[xToNat, hiBound]
      pure (``js.uint16_by_cases, loExpr, ← proveAux hloProp, ← proveAux hhiProp)
    let depHyps := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.fvarId != fv && !d.isImplementationDetail && d.type.containsFVar fv then acc.push d.fvarId else acc
    let (_, g1) ← g.revert depHyps (preserveOrder := true)
    g1.withContext do
      let target ← g1.getType
      let P ← mkLambdaFVars #[xExpr] target
      let casesFn := if !isChar then ``js.int32_cases else ``js.uint16_cases
      let casesProp ← mkAppM casesFn #[loExpr, toExpr cnt, P]
      let mAll ← mkFreshExprMVar casesProp
      let proof ← mkAppOptM lemmaName #[some xExpr, some loExpr, some (toExpr cnt), some hloProof, some hhiProof, some P, some mAll]
      g1.assign proof
      return mAll.mvarId!
  let mut cur := gAll
  for _ in [0:cnt] do
    setGoals [cur]
    let [gHead, gTail] ← cur.applyConst ``And.intro | throwError "expected conjunction"
    setGoals [gHead]
    let rem ← budgetRef.get
    if rem == 0 then throwError "bounded case budget exceeded"
    try
      closeLeaf
      budgetRef.modify (· - 1)
    catch _ =>
      splitBounded budgetRef
    cur := gTail
  setGoals [cur]
  let _ ← cur.applyConst ``True.intro
  setGoals []

elab "ps_bounded" : tactic =>
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := ctx.maxHeartbeats / 4 }) do
    let budgetRef ← IO.mkRef maxBoundedCases
    splitBounded budgetRef
end Bounded

-- Lean's automation, from the quickest to the most thorough. When none of it works, the
-- last steps leave the simplified goal behind for the error message.
macro "ps_close" : tactic => `(tactic| first
  | ps_same
  | (ps_closed; ps_compute)
  | grind
  | decide +kernel
  | ps_quietly ((try simp); ps_loop <;> grind)
  | ps_quietly (simp_all <;> grind)
  | ((fail_if_success ps_closed); ps_compute)
  | ps_quietly (simp_all [js.bind_handle, js.catch_handle, js.pure_handle, js.throw_handle, js.handle_same, js.handle_unit, js.handle_handle]; done)
  | ps_quietly (grind [- Data.EuclideanRing.intDiv, - Data.EuclideanRing.intMod, js.div_toInt, js.mod_toInt, Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le])
  | ps_quietly (simp_all <;> intros <;> grind [- Data.EuclideanRing.intDiv, - Data.EuclideanRing.intMod, js.div_toInt, js.mod_toInt, Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le, Int32.toInt_add, Int32.toInt_sub, Int32.toInt_mul, Int.bmod])
  | ps_quietly ps_bounded
  | simp_all
  | skip)

-- A match is the same without remembering what it looked at.
macro "ps_plain" : tactic => `(tactic| ((repeat' first | split | (congr 1; funext _)); all_goals (first | (with_reducible rfl) | grind only | grind)))

-- Counting is seen as unsigned, because it comes round to its end from the other side when
-- it wraps.
theorem js.toUInt32_toNat (q : Int32) : (q.toUInt32.toNat : Int) = q.toInt % 4294967296 := by
  have h : q.toInt = q.toBitVec.toInt := rfl
  have h2 : q.toUInt32.toNat = q.toBitVec.toNat := rfl
  rw [h, h2, BitVec.toInt_eq_toNat_bmod]
  have := q.toBitVec.isLt
  simp only [Int.bmod]; omega
theorem js.toUInt32_lt (p q : Int32) : (p.toUInt32.toNat < q.toUInt32.toNat) ↔ p.toInt % 4294967296 < q.toInt % 4294967296 := by
  rw [← js.toUInt32_toNat, ← js.toUInt32_toNat]; omega

section Termination
open Lean Meta Elab Tactic

private def isUsedName (n : Name) : Bool :=
  let chars := n.toString.toList
  chars.take 4 == ['u', 's', 'e', 'd'] &&
    let rest := chars.drop 4
    !rest.isEmpty && rest.all Char.isDigit

elab "ps_clear_used" : tactic => do
  let mut g ← getMainGoal
  let toClear ← g.withContext do
    let lctx ← getLCtx
    let mut ids : Array FVarId := #[]
    for decl in lctx do
      if decl.isImplementationDetail || decl.isLet then continue
      if isUsedName decl.userName then
        if ← isProp decl.type then
          ids := ids.push decl.fvarId
    return ids.reverse
  for fv in toClear do
    g ← g.tryClear fv
  replaceMainGoal [g]

elab "ps_clear_unrelated" : tactic => do
  let mut g ← getMainGoal
  let toClear ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let mut relevant : Std.HashSet FVarId := {}
    for fv in (collectFVars {} target).fvarIds do
      relevant := relevant.insert fv
    let lctx ← getLCtx
    let mut changed := true
    while changed do
      changed := false
      for decl in lctx do
        if decl.isLet && relevant.contains decl.fvarId then
          let val ← instantiateMVars decl.value
          for fv in (collectFVars {} val).fvarIds do
            if !relevant.contains fv then
              relevant := relevant.insert fv
              changed := true
    let mut ids : Array FVarId := #[]
    for decl in lctx do
      if decl.isImplementationDetail || decl.isLet then continue
      if !(← isProp decl.type) then continue
      let ty ← instantiateMVars decl.type
      let mentionsRelevant := (collectFVars {} ty).fvarIds.any relevant.contains
      if isUsedName decl.userName || !mentionsRelevant then
        ids := ids.push decl.fvarId
    return ids.reverse
  for fv in toClear do
    g ← g.tryClear fv
  replaceMainGoal [g]

elab "ps_briefly " t:tacticSeq : tactic => do
  let before ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := ctx.maxHeartbeats / 16 }) do
      Core.withCurrHeartbeats (evalTactic t))
    fun _ => do
      before.restore
      throwError "failed"

end Termination

macro "ps_smaller" : tactic => `(tactic| first
  | ps_briefly (ps_clear_unrelated; grind only [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length])
  | ps_briefly (ps_clear_unrelated; decreasing_tactic)
  | ps_briefly (ps_clear_unrelated; grind [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length])
  | ps_briefly (ps_clear_used; (first | decreasing_tactic | grind [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length]))
  | ps_briefly (first | decreasing_tactic | grind [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length] | (simp_all <;> grind [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length])))
-- Doesn't look at the other calls after one that isn't on something smaller.
macro "ps_ends" : tactic => `(tactic| first | (all_goals ps_smaller) | fail "failed to prove termination")
end «PS-»
