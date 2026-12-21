-- | What the checker assumes about code it can't translate: the Lean names it
-- | uses, and models of the foreign functions behind Prelude.
-- |
-- | Everything here is trusted. A wrong model can make a false theorem pass, so
-- | `cli/test` runs these against the JavaScript they describe.
module PursProve.Lean
  ( foreignModel
  , foreignType
  , foreignValue
  , header
  , helpers
  , laws
  , modelsIn
  , quote
  , root
  , shortcut
  , stringLit
  ) where

import Prelude

import Data.Array (any, concatMap, elem)
import Data.Array as Array
import Data.Enum (fromEnum)
import Data.Maybe (Maybe(..))
import Data.String (Pattern(..), contains, joinWith, split)
import Data.String.CodeUnits (toCharArray)
import PursProve.CoreFn (QName(..))

-- | Quoted names can't clash with Lean keywords. PureScript names never contain `»`.
quote :: String -> String
quote name = "«" <> name <> "»"

-- | Every translated name lives under this one, which no PureScript name can hide.
root :: String
root = "«PS-»."

-- Lean's own names start with _root_ here, because a PureScript module can define
-- another `List`, and Lean would pick that one inside the module.

-- | PureScript strings are UTF-16 code units, which Lean's own strings are not.
stringLit :: String -> String
stringLit s = "([" <> joinWith ", " (map (show <<< fromEnum) (toCharArray s)) <> "] : _root_.List _root_.UInt16)"

header :: Array String
header =
  [ "import Lean.Elab.Command"
  , "import Lean.Elab.Tactic.Induction"
  , "set_option match.ignoreUnusedAlts true"
  , "set_option linter.all false"
  , "set_option autoImplicit false"
  , "set_option maxHeartbeats 400000"
  , "set_option Elab.async false"
  , "noncomputable section"
  , ""
  , "-- JavaScript rounds products above 2^53 before wrapping them to 32 bits, so"
  , "-- nothing is assumed about the result there."
  , "opaque «PS-».model.mulRounded : Int32 → Int32 → Int32"
  , "def «PS-».model.mul (x y : Int32) : Int32 :="
  , "  if -9007199254740992 ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ 9007199254740992 then x * y"
  , "  else «PS-».model.mulRounded x y"
  , "-- The one quotient outside the Int range. JavaScript doesn't wrap it."
  , "opaque «PS-».model.divOverflow : Int32"
  , "def «PS-».model.div (x y : Int32) : Int32 :="
  , "  if x = Int32.minValue ∧ y = -1 then «PS-».model.divOverflow else Int32.ofInt (x.toInt / y.toInt)"
  , "def «PS-».model.mod (x y : Int32) : Int32 := if y = 0 then 0 else Int32.ofInt (x.toInt % y.toInt)"
  , "def «PS-».model.degree (x : Int32) : Int32 := Int32.ofInt (min x.toInt.natAbs 2147483647)"
  , ""
  ] <> concatMap (split (Pattern "\n")) [ divisionLemmas, recursionLemmas, firstCommand, knownCommand, anyTerm, loopTactic, libraryModels ]

-- | Lets proofs reason about division as they do over ordinary integers. Lean
-- | checks these along with everything else.
divisionLemmas :: String
divisionLemmas =
  """theorem «PS-».model.ediv_toInt (x y : Int32) (h : ¬(x = Int32.minValue ∧ y = -1)) : (Int32.ofInt (x.toInt / y.toInt)).toInt = x.toInt / y.toInt := by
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
      · have : y.toInt ≤ -2 := by omega
        have e : x.toInt / y.toInt = -(x.toInt / (-y.toInt)) := by simp [Int.ediv_neg]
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
theorem «PS-».model.emod_toInt (x y : Int32) (h : y ≠ 0) : (Int32.ofInt (x.toInt % y.toInt)).toInt = x.toInt % y.toInt := by
  have h3 := Int32.le_toInt y
  have h4 := Int32.toInt_lt y
  have hy0 : y.toInt ≠ 0 := by intro e; apply h; exact Int32.toInt_inj.mp (by simpa using e)
  have a := Int.emod_nonneg x.toInt hy0
  have b := Int.emod_lt x.toInt hy0
  exact Int32.toInt_ofInt_of_le (by omega) (by omega)
theorem «PS-».model.div_toInt (x y : Int32) (h : ¬(x = Int32.minValue ∧ y = -1)) :
    («PS-».model.div x y).toInt = x.toInt / y.toInt := by
  unfold «PS-».model.div; rw [if_neg h]; exact «PS-».model.ediv_toInt x y h
theorem «PS-».model.mod_toInt (x y : Int32) (h : y ≠ 0) : («PS-».model.mod x y).toInt = x.toInt % y.toInt := by
  unfold «PS-».model.mod; rw [if_neg h]; exact «PS-».model.emod_toInt x y h
"""

-- | For recursion on an `Int`. Counting is seen as unsigned, because it comes round
-- | to its end from the other side when it wraps.
recursionLemmas :: String
recursionLemmas =
  """theorem «PS-».model.toUInt32_toNat (q : Int32) : (q.toUInt32.toNat : Int) = q.toInt % 4294967296 := by
  have h : q.toInt = q.toBitVec.toInt := rfl
  have h2 : q.toUInt32.toNat = q.toBitVec.toNat := rfl
  rw [h, h2, BitVec.toInt_eq_toNat_bmod]
  have := q.toBitVec.isLt
  simp only [Int.bmod]; omega
theorem «PS-».model.toUInt32_lt (p q : Int32) :
    (p.toUInt32.toNat < q.toUInt32.toNat) ↔ p.toInt % 4294967296 < q.toInt % 4294967296 := by
  rw [← «PS-».model.toUInt32_toNat, ← «PS-».model.toUInt32_toNat]; omega
theorem «PS-».model.step (m m' : Int32) (h : m' = m - 1) (h0 : m ≠ 0) : m'.toUInt32.toNat < m.toUInt32.toNat := by
  subst h; grind [«PS-».model.toUInt32_lt]
"""

-- | `ps_first ... ps_end` keeps the first of its commands that Lean accepts. It
-- | stops early at an error that isn't about whether a recursion ends.
-- |
-- | `ps_partial` starts the last resort: commands that define the function without
-- | saying that it ends. Lean only allows that where it can't lead to a contradiction,
-- | and this reports it.
firstCommand :: String
firstCommand =
  """open Lean Elab Command in
elab "ps_first " cs:command* " ps_partial " ps:command* " ps_end" : command => do
  let start ← get
  let mut failed := start
  for c in cs do
    set { start with messages := {} }
    elabCommand c
    let after ← get
    let mut ends := true
    for m in after.messages.toList do
      if m.severity == .error && ((← m.data.toString).splitOn "termination").length > 1 then ends := false
    failed := { after with messages := start.messages ++ after.messages }
    if ends then
      set failed
      return
  if ps.size > 0 then
    set { start with messages := {} }
    for c in ps do elabCommand c
    let after ← get
    unless after.messages.hasErrors do
      set { after with messages := start.messages ++ after.messages }
      logInfo "ps_partial"
      return
  set failed
"""

-- | `ps_known ... ps_else ... ps_end` uses the first part, or the second if any of
-- | the first doesn't work.
knownCommand :: String
knownCommand =
  """open Lean Elab Command in
elab "ps_known " cs:command* " ps_else " es:command* " ps_end" : command => do
  let before ← get
  set { before with messages := {} }
  for c in cs do elabCommand c
  let after ← get
  if after.messages.hasErrors then
    set before
    for e in es do elabCommand e
  else set { after with messages := before.messages ++ after.messages }
"""

-- | `ps_any% e` picks a type wherever one was left open. PureScript only allows that
-- | where it makes no difference.
-- |
-- | `ps_same` closes an equation without variables by computing both sides.
anyTerm :: String
anyTerm =
  """open Lean Meta Elab Term in
elab "ps_any% " e:term : term <= expected => do
  let e ← elabTermEnsuringType e expected
  synthesizeSyntheticMVarsNoPostponing
  for m in ← getMVars e do
    unless ← m.isAssigned do
      let t ← instantiateMVars (← m.getType)
      if t.isSort then
        if ← isDefEq t (mkSort 1) then m.assign (mkConst ``Unit)
  instantiateMVars e
-- A class member of the given instance. The instance says which types are meant,
-- where the expected type could show a newtype instead of what's in it.
open Lean Meta Elab Term in
elab "ps_member% " m:ident d:term:max : term => do
  let dict ← elabTerm d none
  let stx ← exprToSyntax dict
  elabTerm (← `($m $stx)) none
open Lean Meta Elab Tactic in
elab "ps_same" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some (_, a, b) := goal.eq? | throwError "not an equation"
  if goal.hasFVar || goal.hasMVar then throwError "not closed"
  if ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b) then closeMainGoal `ps_same (← mkEqRefl a)
  else throwError "not the same"
"""

-- | `ps_loop f g` finds a call of one of these functions in the goal and does an
-- | induction that follows its recursion. What the loop starts with (`go Nil xs`)
-- | is replaced by anything first, because it changes on the way.
loopTactic :: String
loopTactic =
  """-- Unlike `first`, this survives running out of steps.
open Lean Meta Elab Tactic in
elab "ps_quietly " t:tacticSeq : tactic => do
  let before ← saveState
  tryCatchRuntimeEx (Core.withCurrHeartbeats (evalTactic t)) fun _ => do
    before.restore
    throwError "failed"
open Lean Meta Elab Tactic in
elab "ps_loop " names:ident+ : tactic => withMainContext do
  let names ← names.mapM fun n => resolveGlobalConstNoOverload n
  let goal ← instantiateMVars (← getMainTarget)
  let some call := goal.find? fun e => !e.hasLooseBVars && e.getAppFn.isConst && names.contains e.getAppFn.constName! && e.getAppNumArgs > 0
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
  let f := mkIdent (`_root_ ++ name)
  evalTactic (← `(tactic| fun_induction $f $args*))
"""

-- | What Prelude, arrays and strings do in JavaScript.
libraryModels :: String
libraryModels =
  """opaque «PS-».model.World.spec : NonemptyType.{0}
opaque «PS-».model.Thrown.spec : NonemptyType.{0}
instance : Nonempty «PS-».model.World.spec.type := «PS-».model.World.spec.property
instance : Nonempty «PS-».model.Thrown.spec.type := «PS-».model.Thrown.spec.property
-- Running an effect changes the world, and ends in a value or an exception.
abbrev «PS-».model.Effect (A : Type) : Type :=
  «PS-».model.World.spec.type → Except «PS-».model.Thrown.spec.type A × «PS-».model.World.spec.type
def «PS-».model.pureE {A : Type} (a : A) : «PS-».model.Effect A := fun w => (.ok a, w)
def «PS-».model.bindE {A B : Type} (m : «PS-».model.Effect A) (f : A → «PS-».model.Effect B) : «PS-».model.Effect B :=
  fun w => match m w with
    | (.ok a, w') => f a w'
    | (.error e, w') => (.error e, w')
theorem «PS-».model.pureE_bindE {A B : Type} (a : A) (f : A → «PS-».model.Effect B) :
    «PS-».model.bindE («PS-».model.pureE a) f = f a := rfl
theorem «PS-».model.bindE_pureE {A : Type} (m : «PS-».model.Effect A) : «PS-».model.bindE m «PS-».model.pureE = m := by
  funext w; simp only [«PS-».model.bindE, «PS-».model.pureE]; split <;> (symm; assumption)
theorem «PS-».model.bindE_pureE' {A : Type} (m : «PS-».model.Effect A) :
    «PS-».model.bindE m (fun a => «PS-».model.pureE a) = m := «PS-».model.bindE_pureE m
theorem «PS-».model.bindE_bindE {A B C : Type} (m : «PS-».model.Effect A) (f : A → «PS-».model.Effect B) (g : B → «PS-».model.Effect C) :
    «PS-».model.bindE («PS-».model.bindE m f) g = «PS-».model.bindE m (fun a => «PS-».model.bindE (f a) g) := by
  funext w; simp only [«PS-».model.bindE]; rcases m w with ⟨r, w'⟩; cases r <;> rfl
-- Shows that two types are the same but for newtypes, which the compiler has checked
-- but doesn't explain.
structure «PS-».model.Same (A B : Type) : Type where
  to : A → B
  back : B → A
def «PS-».model.Same.refl (A : Type) : «PS-».model.Same A A := ⟨fun x => x, fun x => x⟩
def «PS-».model.Same.symm {A B : Type} (s : «PS-».model.Same A B) : «PS-».model.Same B A := ⟨s.back, s.to⟩
def «PS-».model.Same.function {A B C D : Type} (s : «PS-».model.Same A B) (t : «PS-».model.Same C D) : «PS-».model.Same (A → C) (B → D) :=
  ⟨fun f x => t.to (f (s.back x)), fun f x => t.back (f (s.to x))⟩
def «PS-».model.Same.array {A B : Type} (s : «PS-».model.Same A B) : «PS-».model.Same (List A) (List B) :=
  ⟨List.map s.to, List.map s.back⟩
def «PS-».model.coerce {A B : Type} (s : «PS-».model.Same A B) (x : A) : B := s.to x
open Lean Meta Elab Tactic in
elab "ps_newtype" : tactic => withMainContext do
  for d in ← getLCtx do
    if let .const (.str _ "Newtype$Dict") _ := (← whnfR d.type).getAppFn then
      for back in [false, true] do
        let before ← saveState
        try
          let same ← mkAppM' (← mkProjection d.toExpr `«Coercible0») #[mkConst ``Unit.unit]
          let g ← getMainGoal
          let proof ← if back then mkAppM ``«PS-».model.Same.symm #[same] else pure same
          unless ← isDefEq (← g.getType) (← inferType proof) do throwError "another newtype"
          g.assign proof
          replaceMainGoal []
          return
        catch _ => before.restore
  throwError "no newtype"
syntax "ps_undefined" : tactic
macro_rules | `(tactic| ps_undefined) => `(tactic| first
  | exact ()
  | exact «PS-».model.Same.refl _
  | assumption
  | exact «PS-».model.Same.symm (by assumption)
  | ps_newtype
  | (refine «PS-».model.Same.function ?_ ?_ <;> ps_undefined)
  | (refine «PS-».model.Same.array ?_; ps_undefined)
  | (refine ⟨fun _ => ?_⟩; ps_undefined))
def «PS-».model.traverseArray {M : Type → Type} {A B : Type} (apply : {X Y : Type} → M (X → Y) → M X → M Y)
    (map : {X Y : Type} → (X → Y) → M X → M Y) (pure : {X : Type} → X → M X) (f : A → M B) (xs : List A) : M (List B) :=
  match h : xs with
  | [] => pure []
  | [a] => map (fun a => [a]) (f a)
  | [a, b] => apply (map (fun a b => [a, b]) (f a)) (f b)
  | [a, b, c] => apply (apply (map (fun a b c => [a, b, c]) (f a)) (f b)) (f c)
  | _ :: _ :: _ :: _ :: _ =>
    apply (map (fun xs ys => xs ++ ys) («PS-».model.traverseArray apply map pure f (xs.take (xs.length / 4 * 2))))
      («PS-».model.traverseArray apply map pure f (xs.drop (xs.length / 4 * 2)))
termination_by xs.length
decreasing_by all_goals (simp only [h, List.length_take, List.length_drop, List.length_cons]; omega)
def «PS-».model.arrayInsertAt {A B : Type} (just : List A → B) (nothing : B) (i : Int32) (x : A) (xs : List A) : B :=
  if i < 0 ∨ xs.length < i.toInt.toNat then nothing else just (xs.take i.toInt.toNat ++ x :: xs.drop i.toInt.toNat)
def «PS-».model.arrayDeleteAt {A B : Type} (just : List A → B) (nothing : B) (i : Int32) (xs : List A) : B :=
  if i < 0 ∨ xs.length ≤ i.toInt.toNat then nothing else just (xs.eraseIdx i.toInt.toNat)
def «PS-».model.arrayUpdateAt {A B : Type} (just : List A → B) (nothing : B) (i : Int32) (x : A) (xs : List A) : B :=
  if i < 0 ∨ xs.length ≤ i.toInt.toNat then nothing else just (xs.set i.toInt.toNat x)
def «PS-».model.arrayFindIndex {A B : Type} (just : Int32 → B) (nothing : B) (f : A → Bool) (xs : List A) : B :=
  match xs.findIdx? f with
    | some i => just (Int32.ofNat i)
    | none => nothing
def «PS-».model.eqArray {A : Type} (f : A → A → Bool) (xs ys : List A) : Bool := match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => f x y && «PS-».model.eqArray f xs ys
  | _, _ => false
def «PS-».model.ordArray {A : Type} (f : A → A → Int32) (xs ys : List A) : Int32 := match xs, ys with
  | [], [] => 0
  | _ :: _, [] => -1
  | [], _ :: _ => 1
  | x :: xs, y :: ys => if f x y = 0 then «PS-».model.ordArray f xs ys else f x y
def «PS-».model.arrayLength {A : Type} (xs : List A) : Int32 := Int32.ofNat xs.length
def «PS-».model.arrayIndex {A B : Type} (just : A → B) (nothing : B) (xs : List A) (i : Int32) : B :=
  if i < 0 then nothing else match xs[i.toInt.toNat]? with
    | some x => just x
    | none => nothing
def «PS-».model.arrayUncons {A B : Type} (empty : Unit → B) (next : A → List A → B) (xs : List A) : B := match xs with
  | [] => empty ()
  | x :: xs => next x xs
def «PS-».model.arrayRange (i j : Int32) : List Int32 :=
  if i ≤ j then (List.range ((j.toInt - i.toInt).toNat + 1)).map (fun n : Nat => Int32.ofInt (i.toInt + n))
  else (List.range ((i.toInt - j.toInt).toNat + 1)).map (fun n : Nat => Int32.ofInt (i.toInt - n))
def «PS-».model.arrayReplicate {A : Type} (n : Int32) (x : A) : List A := List.replicate n.toInt.toNat x
def «PS-».model.arraySlice {A : Type} (i j : Int32) (xs : List A) : List A :=
  let at_ (k : Int32) : Nat := if k < 0 then (xs.length + k.toInt).toNat else k.toInt.toNat
  (xs.take (at_ j)).drop (at_ i)
def «PS-».model.showInt (n : Int32) : List UInt16 := (toString n.toInt).toList.map (fun c => c.toNat.toUInt16)
def «PS-».model.arrayMapWithIndex {A B : Type} (f : Int32 → A → B) (xs : List A) : List B :=
  xs.mapIdx (fun i x => f (Int32.ofNat i) x)
-- The compiler turns these into JavaScript operators, which treat NaN and -0.0
-- unlike the definitions in Prelude, so nothing is assumed about them there.
opaque «PS-».model.numberUnclear : Float → Float → Bool
opaque «PS-».model.numberNegated : Float → Float
def «PS-».model.numberGreater (x y : Float) : Bool :=
  if x == x && y == y then decide (y < x) else «PS-».model.numberUnclear x y
def «PS-».model.numberGreaterOrEqual (x y : Float) : Bool :=
  if x == x && y == y then decide (y ≤ x) else «PS-».model.numberUnclear x y
def «PS-».model.numberNegate (x : Float) : Float := if x == 0.0 then «PS-».model.numberNegated x else 0.0 - x
"""

-- | How things behave that come with these definitions.
laws :: Array String -> Array String
laws defs = effects <> coercions
  where
  effects = if any (contains (Pattern (root <> "«Effect»."))) defs then map (\l -> root <> "model." <> l) [ "pureE_bindE", "bindE_pureE", "bindE_pureE'", "bindE_bindE" ] else []
  coercions = if elem (root <> "model.coerce") defs then map (\l -> root <> "model.Same." <> l) [ "refl", "symm", "function", "array" ] else []

-- | Facts that help with a theorem that uses these definitions. Only `grind` takes them.
helpers :: Array String -> Array String
helpers defs =
  if any (\m -> elem (root <> "model." <> m) defs) [ "div", "mod" ] then
    [ "= " <> root <> "model.div_toInt", "= " <> root <> "model.mod_toInt", "_root_.Int32.lt_iff_toInt_lt", "_root_.Int32.le_iff_toInt_le" ]
  else []

-- | The models a piece of Lean uses, which its proof has to unfold.
modelsIn :: String -> Array String
modelsIn text = Array.filter (\m -> contains (Pattern m) text) $ map (\m -> root <> "model." <> m)
  [ "mul"
  , "div"
  , "mod"
  , "degree"
  , "traverseArray"
  , "arrayInsertAt"
  , "arrayDeleteAt"
  , "arrayUpdateAt"
  , "arrayFindIndex"
  , "coerce"
  , "eqArray"
  , "ordArray"
  , "arrayLength"
  , "arrayIndex"
  , "arrayUncons"
  , "arrayRange"
  , "arrayReplicate"
  , "showInt"
  , "arraySlice"
  , "arrayMapWithIndex"
  , "numberGreater"
  , "numberGreaterOrEqual"
  , "numberNegate"
  ]

foreignType :: QName -> Maybe String
foreignType (QName home name) = case home, name of
  "Prim", "Int" -> Just "_root_.Int32"
  "Prim", "Number" -> Just "_root_.Float"
  "Prim", "Boolean" -> Just "_root_.Bool"
  "Prim", "String" -> Just "(_root_.List _root_.UInt16)"
  "Prim", "Char" -> Just "_root_.UInt16"
  "Prim", "Array" -> Just "_root_.List"
  -- The compiler passes nothing useful for this constraint.
  "Prim", "Partial" -> Just "_root_.Unit"
  "Prim.Coerce", "Coercible" -> Just "«PS-».model.Same"
  "Data.Unit", "Unit" -> Just "_root_.Unit"
  "Effect", "Effect" -> Just "«PS-».model.Effect"
  _, _ -> Nothing

-- | A value of each of those types.
foreignValue :: QName -> Maybe String
foreignValue (QName home name) = case home, name of
  "Prim", "Int" -> Just "(0 : _root_.Int32)"
  "Prim", "Number" -> Just "(0.0 : _root_.Float)"
  "Prim", "Boolean" -> Just "false"
  "Prim", "String" -> Just "[]"
  "Prim", "Char" -> Just "(0 : _root_.UInt16)"
  "Prim", "Array" -> Just "[]"
  "Data.Unit", "Unit" -> Just "()"
  "Effect", "Effect" -> Just "(fun w => (.error (_root_.Classical.choice inferInstance), w))"
  _, _ -> Nothing

-- | Lean terms for foreign functions, by the name PureScript gives them.
foreignModel :: QName -> Maybe String
foreignModel (QName home name) = case home, name of
  "Data.Unit", "unit" -> Just "()"
  "Data.Eq", "eqIntImpl" -> Just (eq "_root_.Int32")
  "Data.Eq", "eqNumberImpl" -> Just "(fun x y : _root_.Float => x == y)"
  "Data.Eq", "eqArrayImpl" -> Just "«PS-».model.eqArray"
  "Data.Eq", "eqBooleanImpl" -> Just (eq "_root_.Bool")
  "Data.Eq", "eqStringImpl" -> Just (eq "_root_.List _root_.UInt16")
  "Data.Eq", "eqCharImpl" -> Just (eq "_root_.UInt16")
  "Data.Ord", "ordIntImpl" -> Just "(fun lt eq gt (x y : _root_.Int32) => if x < y then lt else if x = y then eq else gt)"
  "Data.Ord", "ordNumberImpl" -> Just "(fun lt eq gt (x y : _root_.Float) => if x < y then lt else if x == y then eq else gt)"
  "Data.Ord", "ordStringImpl" -> Just "(fun lt eq gt (x y : _root_.List _root_.UInt16) => if x < y then lt else if x = y then eq else gt)"
  "Data.Ord", "ordArrayImpl" -> Just "«PS-».model.ordArray"
  "Data.Ord", "ordBooleanImpl" -> Just "(fun lt eq gt (x y : _root_.Bool) => if x = y then eq else if y then lt else gt)"
  "Data.Ord", "ordCharImpl" -> Just "(fun lt eq gt (x y : _root_.UInt16) => if x < y then lt else if x = y then eq else gt)"
  "Data.Semiring", "intAdd" -> Just "(fun x y : _root_.Int32 => x + y)"
  "Data.Semiring", "intMul" -> Just "«PS-».model.mul"
  "Data.Semiring", "numAdd" -> Just "(fun x y : _root_.Float => x + y)"
  "Data.Semiring", "numMul" -> Just "(fun x y : _root_.Float => x * y)"
  "Data.Ring", "numSub" -> Just "(fun x y : _root_.Float => x - y)"
  "Data.EuclideanRing", "numDiv" -> Just "(fun x y : _root_.Float => x / y)"
  "Data.Bounded", "topInt" -> Just "(2147483647 : _root_.Int32)"
  "Data.Bounded", "bottomInt" -> Just "(-2147483648 : _root_.Int32)"
  "Data.Bounded", "topChar" -> Just "(65535 : _root_.UInt16)"
  "Data.Bounded", "bottomChar" -> Just "(0 : _root_.UInt16)"
  "Data.Ring", "intSub" -> Just "(fun x y : _root_.Int32 => x - y)"
  "Data.EuclideanRing", "intDegree" -> Just "«PS-».model.degree"
  "Data.EuclideanRing", "intDiv" -> Just "«PS-».model.div"
  "Data.EuclideanRing", "intMod" -> Just "«PS-».model.mod"
  "Data.HeytingAlgebra", "boolConj" -> Just "(fun x y : _root_.Bool => x && y)"
  "Data.HeytingAlgebra", "boolDisj" -> Just "(fun x y : _root_.Bool => x || y)"
  "Data.HeytingAlgebra", "boolNot" -> Just "(fun x : _root_.Bool => !x)"
  "Data.Semigroup", "concatString" -> Just "(fun x y : _root_.List _root_.UInt16 => x ++ y)"
  "Data.Semigroup", "concatArray" -> Just "(fun x y => _root_.List.append x y)"
  "Data.Functor", "arrayMap" -> Just "(fun f xs => _root_.List.map f xs)"
  "Control.Apply", "arrayApply" -> Just "(fun fs xs => _root_.List.flatMap (fun f => _root_.List.map f xs) fs)"
  "Control.Bind", "arrayBind" -> Just "(fun xs f => _root_.List.flatMap f xs)"
  "Data.Show", "showIntImpl" -> Just "«PS-».model.showInt"
  "Data.FunctorWithIndex", "mapWithIndexArray" -> Just "«PS-».model.arrayMapWithIndex"
  "Data.Foldable", "foldrArray" -> Just "(fun f b xs => _root_.List.foldr f b xs)"
  "Data.Foldable", "foldlArray" -> Just "(fun f b xs => _root_.List.foldl f b xs)"
  "Data.Traversable", "traverseArrayImpl" -> Just "«PS-».model.traverseArray"
  "Data.Array", "_insertAt" -> Just "«PS-».model.arrayInsertAt"
  "Data.Array", "_deleteAt" -> Just "«PS-».model.arrayDeleteAt"
  "Data.Array", "_updateAt" -> Just "«PS-».model.arrayUpdateAt"
  "Data.Array", "findIndexImpl" -> Just "«PS-».model.arrayFindIndex"
  "Safe.Coerce", "coerce" -> Just "«PS-».model.coerce"
  "Data.Array", "length" -> Just "«PS-».model.arrayLength"
  "Data.Array", "indexImpl" -> Just "«PS-».model.arrayIndex"
  "Data.Array", "unconsImpl" -> Just "«PS-».model.arrayUncons"
  "Data.Array", "rangeImpl" -> Just "«PS-».model.arrayRange"
  "Data.Array", "replicateImpl" -> Just "«PS-».model.arrayReplicate"
  "Data.Array", "sliceImpl" -> Just "«PS-».model.arraySlice"
  "Data.Array", "reverse" -> Just "(fun xs => _root_.List.reverse xs)"
  "Data.Array", "concat" -> Just "(fun xs => _root_.List.flatten xs)"
  "Data.Array", "filterImpl" -> Just "(fun f xs => _root_.List.filter f xs)"
  "Data.Array", "zipWithImpl" -> Just "(fun f xs ys => _root_.List.zipWith f xs ys)"
  "Data.Array", "anyImpl" -> Just "(fun f xs => _root_.List.any xs f)"
  "Data.Array", "allImpl" -> Just "(fun f xs => _root_.List.all xs f)"
  -- Written with a mutable copy.
  "Data.Array", "snoc" -> Just "(fun xs x => xs ++ [x])"
  "Data.String.CodeUnits", "length" -> Just "«PS-».model.arrayLength"
  "Data.String.CodeUnits", "take" -> Just "(fun (n : _root_.Int32) (s : _root_.List _root_.UInt16) => _root_.List.take n.toInt.toNat s)"
  "Data.String.CodeUnits", "drop" -> Just "(fun (n : _root_.Int32) (s : _root_.List _root_.UInt16) => _root_.List.drop n.toInt.toNat s)"
  "Data.String.CodeUnits", "singleton" -> Just "(fun c : _root_.UInt16 => [c])"
  "Data.String.CodeUnits", "toCharArray" -> Just "(fun s : _root_.List _root_.UInt16 => s)"
  "Data.String.CodeUnits", "fromCharArray" -> Just "(fun s : _root_.List _root_.UInt16 => s)"
  "Effect", "pureE" -> Just "«PS-».model.pureE"
  "Effect", "bindE" -> Just "«PS-».model.bindE"
  _, _ -> Nothing
  where
  eq t = "(fun x y : " <> t <> " => _root_.Decidable.decide (x = y))"

-- | A class member (or a function built on one) used at a known instance reads
-- | better as the operation itself, and Lean's automation knows it natively.
shortcut :: QName -> QName -> Array String -> Maybe String
shortcut (QName _ member) (QName home instance_) args = case instance_ of
  "eqInt" | home == "Data.Eq" -> equality
  "eqBoolean" | home == "Data.Eq" -> equality
  "eqString" | home == "Data.Eq" -> equality
  "eqChar" | home == "Data.Eq" -> equality
  "ordInt" | home == "Data.Ord" -> case member of
    "lessThan" -> decided "<"
    "lessThanOrEq" -> decided "≤"
    "greaterThan" -> decided ">"
    "greaterThanOrEq" -> decided "≥"
    _ -> Nothing
  "eqNumber" | home == "Data.Eq" -> case member of
    "eq" -> infix_ "=="
    "notEq" -> infix_ "!="
    _ -> Nothing
  "ordNumber" | home == "Data.Ord" -> case member of
    "lessThan" -> decided "<"
    "lessThanOrEq" -> decided "≤"
    "greaterThan" -> prefix "«PS-».model.numberGreater"
    "greaterThanOrEq" -> prefix "«PS-».model.numberGreaterOrEqual"
    _ -> Nothing
  "semiringNumber" | home == "Data.Semiring" -> case member of
    "add" -> infix_ "+"
    "mul" -> infix_ "*"
    _ -> Nothing
  "ringNumber" | home == "Data.Ring" -> case member of
    "sub" -> infix_ "-"
    "negate" -> prefix "«PS-».model.numberNegate"
    _ -> Nothing
  "euclideanRingNumber" | home == "Data.EuclideanRing" -> case member of
    "div" -> infix_ "/"
    _ -> Nothing
  "semiringInt" | home == "Data.Semiring" -> case member of
    "add" -> infix_ "+"
    "mul" -> prefix "«PS-».model.mul"
    "zero" -> constant "(0 : _root_.Int32)"
    "one" -> constant "(1 : _root_.Int32)"
    _ -> Nothing
  "ringInt" | home == "Data.Ring" -> case member of
    "sub" -> infix_ "-"
    "negate" -> prefix "-"
    _ -> Nothing
  "euclideanRingInt" | home == "Data.EuclideanRing" -> case member of
    "div" -> prefix "«PS-».model.div"
    "mod" -> prefix "«PS-».model.mod"
    "degree" -> prefix "«PS-».model.degree"
    _ -> Nothing
  "heytingAlgebraBoolean" | home == "Data.HeytingAlgebra" -> case member of
    "conj" -> infix_ "&&"
    "disj" -> infix_ "||"
    "not" -> prefix "!"
    "tt" -> constant "true"
    "ff" -> constant "false"
    _ -> Nothing
  "categoryFn" | home == "Control.Category", member == "identity" -> case Array.uncons args of
    Nothing -> Just "(fun x => x)"
    Just { head, tail } -> Just (if Array.null tail then head else "(" <> joinWith " " (Array.cons head tail) <> ")")
  "semigroupoidFn" | home == "Control.Semigroupoid", member == "compose" ->
    Just (if Array.null args then "_root_.Function.comp" else "(_root_.Function.comp " <> joinWith " " args <> ")")
  _ -> Nothing
  where
  equality = case member of
    "eq" -> decided "="
    "notEq" -> decided "≠"
    _ -> Nothing
  decided op = binary \a b -> "(_root_.Decidable.decide (" <> a <> " " <> op <> " " <> b <> "))"
  infix_ op = binary \a b -> "(" <> a <> " " <> op <> " " <> b <> ")"
  binary f = case Array.uncons args of
    Just { head: a, tail } | Just { head: b, tail: [] } <- Array.uncons tail -> Just (f a b)
    _ -> Nothing
  prefix f = if Array.null args then Nothing else Just ("(" <> f <> " " <> joinWith " " args <> ")")
  constant c = if Array.null args then Just c else Nothing
