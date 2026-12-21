-- | What the checker assumes about code it can't translate: the Lean names it
-- | uses, and models of the foreign functions behind Prelude.
-- |
-- | Everything here is trusted. A wrong model can make a false theorem pass, so
-- | `cli/test` runs these against the JavaScript they describe.
module PursProve.Lean
  ( foreignModel
  , foreignType
  , header
  , helpers
  , modelsIn
  , quote
  , root
  , shortcut
  , stringLit
  ) where

import Prelude

import Data.Array (any, elem)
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
  [ "import Init"
  , "set_option match.ignoreUnusedAlts true"
  , "set_option linter.all false"
  , "set_option autoImplicit false"
  , "set_option maxHeartbeats 400000"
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
  ] <> split (Pattern "\n") divisionLemmas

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

-- | Facts that help with a theorem that uses these definitions.
helpers :: Array String -> Array String
helpers defs =
  if any (\m -> elem (root <> "model." <> m) defs) [ "div", "mod" ] then
    [ "= " <> root <> "model.div_toInt", "= " <> root <> "model.mod_toInt", "_root_.Int32.lt_iff_toInt_lt", "_root_.Int32.le_iff_toInt_le" ]
  else []

-- | The models a piece of Lean uses, which its proof has to unfold.
modelsIn :: String -> Array String
modelsIn text = Array.filter (\m -> contains (Pattern m) text) (map (\m -> root <> "model." <> m) [ "mul", "div", "mod", "degree" ])

foreignType :: QName -> Maybe String
foreignType (QName home name) = case home, name of
  "Prim", "Int" -> Just "_root_.Int32"
  "Prim", "Boolean" -> Just "_root_.Bool"
  "Prim", "String" -> Just "(_root_.List _root_.UInt16)"
  "Prim", "Char" -> Just "_root_.UInt16"
  "Prim", "Array" -> Just "_root_.List"
  "Data.Unit", "Unit" -> Just "_root_.Unit"
  _, _ -> Nothing

-- | Lean terms for foreign functions, by the name PureScript gives them.
foreignModel :: QName -> Maybe String
foreignModel (QName home name) = case home, name of
  "Data.Unit", "unit" -> Just "()"
  "Data.Eq", "eqIntImpl" -> Just (eq "_root_.Int32")
  "Data.Eq", "eqBooleanImpl" -> Just (eq "_root_.Bool")
  "Data.Eq", "eqStringImpl" -> Just (eq "_root_.List _root_.UInt16")
  "Data.Eq", "eqCharImpl" -> Just (eq "_root_.UInt16")
  "Data.Ord", "ordIntImpl" -> Just "(fun lt eq gt (x y : _root_.Int32) => if x < y then lt else if x = y then eq else gt)"
  "Data.Ord", "ordBooleanImpl" -> Just "(fun lt eq gt (x y : _root_.Bool) => if x = y then eq else if y then lt else gt)"
  "Data.Ord", "ordCharImpl" -> Just "(fun lt eq gt (x y : _root_.UInt16) => if x < y then lt else if x = y then eq else gt)"
  "Data.Semiring", "intAdd" -> Just "(fun x y : _root_.Int32 => x + y)"
  "Data.Semiring", "intMul" -> Just "«PS-».model.mul"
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
