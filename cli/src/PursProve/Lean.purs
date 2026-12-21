-- | What the checker assumes about code it can't translate: the Lean names it
-- | uses, and models of the foreign functions behind Prelude.
-- |
-- | Everything here is trusted. A wrong model can make a false theorem pass, so
-- | `cli/test` runs these against the JavaScript they describe.
module PursProve.Lean
  ( foreignModel
  , foreignNeeds
  , foreignType
  , foreignValue
  , header
  , helpers
  , laws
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
import Data.String (Pattern(..), joinWith, split)
import Data.String.CodeUnits (toCharArray)
import PursProve.CoreFn (QName(..))
import PursProve.Models (libraryModels)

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

-- | How things behave that come with these definitions.
laws :: Array String -> Array String
laws defs =
  if elem (root <> "model.coerce") defs then map (\l -> root <> "model.Same." <> l) [ "refl", "symm", "function", "array" ] else []

-- | Facts that help with a theorem that uses these definitions. Only `grind` takes them.
helpers :: Array String -> Array String
helpers defs =
  if any (\m -> elem (root <> "model." <> m) defs) [ "div", "mod" ] then
    [ "= " <> root <> "model.div_toInt", "= " <> root <> "model.mod_toInt", "_root_.Int32.lt_iff_toInt_lt", "_root_.Int32.le_iff_toInt_le" ]
  else []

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
  "Effect.Aff", "Aff" -> Just "«PS-».model.Aff"
  "Effect.Exception", "Error" -> Just "«PS-».model.Error"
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
  "Effect", "Effect" -> Just "«PS-».model.forever"
  "Effect.Aff", "Aff" -> Just "«PS-».model.forever"
  "Effect.Exception", "Error" -> Just "(_root_.Classical.choice inferInstance : «PS-».model.Error)"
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
  "Data.Array", "sortByImpl" -> model "arraySort"
  "Data.Array", "partitionImpl" -> Just "(fun f xs => ({ «no» := _root_.List.filter (fun x => !(f x)) xs, «yes» := _root_.List.filter f xs } : «PS-».«{no, yes}» _ _))"
  "Data.Array", "findMapImpl" -> model "arrayFindMap"
  "Data.Array", "findLastIndexImpl" -> model "arrayFindLastIndex"
  "Data.Array", "scanlImpl" -> model "arrayScanl"
  "Data.Array", "scanrImpl" -> model "arrayScanr"
  "Data.Array", "fromFoldableImpl" -> model "arrayFromFoldable"
  -- Not foreign, but it looks up the index without checking it.
  "Data.Array", "find" -> Just "(fun f xs => match _root_.List.find? f xs with | some x => «PS-».«Data».«Maybe».«Maybe».«Just» x | none => «PS-».«Data».«Maybe».«Maybe».«Nothing»)"
  -- Not foreign either, but this one crashes if it finds nothing where it just did.
  "Data.Array", "deleteBy" -> model "arrayDeleteBy"
  -- These change arrays in place, out of sight.
  "Data.Array", "nubByEq" -> model "arrayNubByEq"
  "Data.Array", "nubBy" -> Just "(«PS-».model.arrayNubBy (fun o => match o with | «PS-».«Data».«Ordering».«Ordering».«GT» => 1 | «PS-».«Data».«Ordering».«Ordering».«EQ» => 0 | «PS-».«Data».«Ordering».«Ordering».«LT» => -1))"
  "Data.Array", "groupBy" -> model "arrayGroupBy"
  "Data.Array", "intersperse" -> model "arrayIntersperse"
  "Data.String.Common", "replace" -> model "stringReplace"
  "Data.String.Common", "replaceAll" -> model "stringReplaceAll"
  "Data.String.Common", "split" -> model "stringSplit"
  "Data.String.Common", "trim" -> model "stringTrim"
  "Data.String.Common", "joinWith" -> model "stringJoin"
  "Data.String.Unsafe", "charAt" -> model "charAtUnsafe"
  "Data.String.Unsafe", "char" -> model "charOnly"
  "Data.String.CodeUnits", "_charAt" -> model "charAt"
  "Data.String.CodeUnits", "_toChar" -> model "toChar"
  "Data.String.CodeUnits", "countPrefix" -> model "stringCountPrefix"
  "Data.String.CodeUnits", "_indexOf" -> model "stringIndexOf"
  "Data.String.CodeUnits", "_indexOfStartingAt" -> model "stringIndexOfFrom"
  "Data.String.CodeUnits", "_lastIndexOf" -> model "stringLastIndexOf"
  "Data.String.CodeUnits", "_lastIndexOfStartingAt" -> model "stringLastIndexOfFrom"
  "Data.String.CodeUnits", "slice" -> model "arraySlice"
  "Data.String.CodeUnits", "splitAt" -> Just "(fun (i : _root_.Int32) (s : _root_.List _root_.UInt16) => ({ «after» := _root_.List.drop i.toInt.toNat s, «before» := _root_.List.take i.toInt.toNat s } : «PS-».«{after, before}» _ _))"
  -- These take a fallback for old engines first. Node only uses the ones for `singleton`.
  "Data.String.CodePoints", "_singleton" -> Just "(fun singleton => singleton)"
  "Data.String.CodePoints", "_fromCodePointArray" -> Just "(fun singleton xs => _root_.List.flatMap singleton xs)"
  "Data.String.CodePoints", "_toCodePointArray" -> Just "(fun at0 s => _root_.List.map at0 («PS-».model.stringPoints s))"
  "Data.String.CodePoints", "_codePointAt" -> model "pointAt"
  "Data.String.CodePoints", "_countPrefix" -> model "pointCountPrefix"
  "Data.String.CodePoints", "_take" -> model "pointTake"
  "Data.String.CodePoints", "_unsafeCodePointAt0" -> model "pointAt0"
  "Data.Enum", "toCharCode" -> Just "(fun c : _root_.UInt16 => _root_.Int32.ofNat c.toNat)"
  "Data.Enum", "fromCharCode" -> Just "(fun n : _root_.Int32 => n.toUInt32.toUInt16)"
  "Data.Show", "showCharImpl" -> model "showChar"
  "Data.Show", "showStringImpl" -> model "showString"
  "Data.Show", "showArrayImpl" -> model "showArray"
  "Data.Show.Generic", "intercalate" -> model "stringJoin"
  "Data.Int", "toNumber" -> model "toNumber"
  "Data.Int", "fromNumberImpl" -> model "fromNumber"
  "Data.Int", "quot" -> model "quot"
  "Data.Int", "rem" -> model "rem"
  "Data.Int", "pow" -> model "pow"
  "Data.Int", "toStringAs" -> model "showIntAs"
  "Data.Int", "fromStringAsImpl" -> model "fromStringAs"
  "Data.Int.Bits", "and" -> Just "(fun x y : _root_.Int32 => x &&& y)"
  "Data.Int.Bits", "or" -> Just "(fun x y : _root_.Int32 => x ||| y)"
  "Data.Int.Bits", "xor" -> Just "(fun x y : _root_.Int32 => x ^^^ y)"
  "Data.Int.Bits", "shl" -> Just "(fun x y : _root_.Int32 => x <<< y)"
  "Data.Int.Bits", "shr" -> Just "(fun x y : _root_.Int32 => x >>> y)"
  "Data.Int.Bits", "zshr" -> model "zshr"
  "Data.Int.Bits", "complement" -> Just "(fun x : _root_.Int32 => ~~~x)"
  "Data.Number", "nan" -> Just "((0.0 : _root_.Float) / 0.0)"
  "Data.Number", "infinity" -> Just "((1.0 : _root_.Float) / 0.0)"
  "Data.Number", "isNaN" -> Just "(fun x : _root_.Float => !(x == x))"
  "Data.Number", "isFinite" -> Just "(fun x : _root_.Float => x - x == 0.0)"
  "Data.Number", "abs" -> Just "(fun x : _root_.Float => x.abs)"
  "Data.Number", "sqrt" -> Just "(fun x : _root_.Float => x.sqrt)"
  "Data.Number", "floor" -> model "numberFloor"
  "Data.Number", "ceil" -> model "numberCeil"
  "Data.Number", "trunc" -> model "numberTrunc"
  "Data.Number", "round" -> model "numberRound"
  "Partial.Unsafe", "unsafePartial" -> Just "(fun f => f ())"
  "Data.String.CodeUnits", "length" -> Just "«PS-».model.arrayLength"
  "Data.String.CodeUnits", "take" -> Just "(fun (n : _root_.Int32) (s : _root_.List _root_.UInt16) => _root_.List.take n.toInt.toNat s)"
  "Data.String.CodeUnits", "drop" -> Just "(fun (n : _root_.Int32) (s : _root_.List _root_.UInt16) => _root_.List.drop n.toInt.toNat s)"
  "Data.String.CodeUnits", "singleton" -> Just "(fun c : _root_.UInt16 => [c])"
  "Data.String.CodeUnits", "toCharArray" -> Just "(fun s : _root_.List _root_.UInt16 => s)"
  "Data.String.CodeUnits", "fromCharArray" -> Just "(fun s : _root_.List _root_.UInt16 => s)"
  "Effect", "pureE" -> Just "«PS-».model.pureE"
  "Effect", "bindE" -> Just "«PS-».model.bindE"
  "Effect", "forE" -> model "forE"
  "Effect", "foreachE" -> model "foreachE"
  "Effect.Exception", "throwException" -> model "throwException"
  "Effect.Exception", "catchException" -> model "catchException"
  "Effect.Aff", "_pure" -> model "pureE"
  "Effect.Aff", "_map" -> model "mapE"
  "Effect.Aff", "_bind" -> model "bindE"
  "Effect.Aff", "_throwError" -> model "throwE"
  "Effect.Aff", "_catchError" -> model "catchE"
  "Effect.Aff", "_liftEffect" -> model "liftE"
  _, _ -> Nothing
  where
  model called = Just ("«PS-».model." <> called)
  eq t = "(fun x y : " <> t <> " => _root_.Decidable.decide (x = y))"

-- | The records and types that those terms mention, and how many arguments they
-- | leave out from the start.
foreignNeeds :: QName -> { records :: Array (Array String), types :: Array QName, skips :: Int }
foreignNeeds (QName home name) = case home, name of
  "Data.Array", "partitionImpl" -> none { records = [ [ "no", "yes" ] ] }
  "Data.Array", "find" -> none { types = [ QName "Data.Maybe" "Maybe" ] }
  "Data.Array", "nubBy" -> none { types = [ QName "Data.Ordering" "Ordering" ] }
  "Data.String.CodeUnits", "splitAt" -> none { records = [ [ "after", "before" ] ] }
  "Data.String.CodePoints", _ | elem name [ "_toCodePointArray", "_codePointAt", "_countPrefix", "_take", "_unsafeCodePointAt0" ] -> none { skips = 1 }
  _, _ -> none
  where
  none = { records: [], types: [], skips: 0 }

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
  "monadThrowAff" | home == "Effect.Aff" -> effect
  "monadErrorAff" | home == "Effect.Aff" -> effect
  "monadEffectAff" | home == "Effect.Aff" -> effect
  -- Lean only accepts a program that may run forever if it can see these.
  "functorEffect" | home == "Effect" -> effect
  "applicativeEffect" | home == "Effect" -> effect
  "bindEffect" | home == "Effect" -> effect
  "functorAff" | home == "Effect.Aff" -> effect
  "applicativeAff" | home == "Effect.Aff" -> effect
  "bindAff" | home == "Effect.Aff" -> effect
  "categoryFn" | home == "Control.Category", member == "identity" -> case Array.uncons args of
    Nothing -> Just "(fun x => x)"
    Just { head, tail } -> Just (if Array.null tail then head else "(" <> joinWith " " (Array.cons head tail) <> ")")
  "semigroupoidFn" | home == "Control.Semigroupoid", member == "compose" ->
    Just (if Array.null args then "_root_.Function.comp" else "(_root_.Function.comp " <> joinWith " " args <> ")")
  _ -> Nothing
  where
  effect = case member of
    "map" -> prefix "«PS-».model.mapE"
    "pure" -> prefix "«PS-».model.pureE"
    "bind" -> prefix "«PS-».model.bindE"
    "throwError" -> prefix "«PS-».model.throwE"
    "catchError" -> prefix "«PS-».model.catchE"
    "liftEffect" -> prefix "«PS-».model.liftE"
    _ -> Nothing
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
