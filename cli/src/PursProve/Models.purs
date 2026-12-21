-- | What Prelude, arrays, strings and numbers do in JavaScript, written in Lean.
-- |
-- | All of this is trusted, except what it says as a theorem. `Edges.Proofs` in the
-- | examples compares it with JavaScript.
module PursProve.Models
  ( equationsFor
  , handling
  , libraryModels
  , modelsIn
  ) where

import Prelude

import Data.Array (concatMap, elem, filter, mapMaybe, nub)
import Data.Array as Array
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String (Pattern(..), split, stripPrefix)
import Data.String.CodeUnits (takeWhile) as String
import Data.String.Common (joinWith)
import Data.Tuple (Tuple(..))

prefix :: String
prefix = "«PS-».model."

-- | The models a piece of Lean uses, which its proof has to unfold.
modelsIn :: String -> Array String
modelsIn text = map (prefix <> _) (grow (direct text))
  where
  grow names =
    let
      more = nub (names <> concatMap (\n -> filter (flip Map.member definitions) (fromMaybe [] (Map.lookup n definitions))) names)
    in
      if Array.length more == Array.length names then names else grow more

-- | Every definition below, with the ones it uses.
definitions :: Map String (Array String)
definitions = Map.fromFoldable (mapMaybe definition (split (Pattern "\n\n") (joinWith "\n" (map separate (split (Pattern "\n") libraryModels)))))
  where
  separate line = if elem (String.takeWhile (_ /= ' ') line) [ "def", "theorem", "opaque", "--", "instance", "abbrev", "inductive", "noncomputable", "section", "variable", "end", "@[partial_fixpoint_monotone]", "structure", "open", "elab", "syntax", "macro_rules" ] then "\n" <> line else line
  definition block = do
    rest <- stripPrefix (Pattern ("def " <> prefix)) block
    let name = word rest
    if elem name opaque then Nothing else Just (Tuple name (filter (_ /= name) (mentioned rest)))

word :: String -> String
word = String.takeWhile (\c -> (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '\'' || c == '.')

mentioned :: String -> Array String
mentioned text = nub (map word (Array.drop 1 (split (Pattern prefix) text)))

direct :: String -> Array String
direct = filter (\n -> Map.member n definitions || elem n [ "mul", "div", "mod", "degree" ]) <<< mentioned

-- | Proofs use laws about these, and not what they are.
opaque :: Array String
opaque = [ "handleE", "Same.refl", "Same.symm", "Same.function", "Same.array", "arraySortSteps", "arrayMerge", "arrayMergeInto" ]

-- | What proofs may use in place of a definition.
equationsFor :: Map String (Array String)
equationsFor = Map.fromFoldable
  [ Tuple (prefix <> "arraySort") (map (prefix <> _) [ "arraySort_length", "arraySort_any", "arraySort_all" ])
  , Tuple (prefix <> "toNumber") (map (prefix <> _) [ "toNumber", "zeroOf_eq", "zeroOf_eq'" ])
  , effects "pureE" [ "pureE_bindE", "bindE_pureE", "bindE_pureE'", "bindE_unit", "pureE_catchE" ]
  , effects "bindE" [ "pureE_bindE", "bindE_pureE", "bindE_pureE'", "bindE_unit", "bindE_bindE" ]
  , effects "throwE" [ "throwE_bindE", "throwE_catchE", "catchE_throwE", "catchE_throwE'" ]
  , effects "catchE" [ "pureE_catchE", "throwE_catchE", "catchE_throwE", "catchE_throwE'", "catchE_catchE" ]
  , effects "liftE" [ "liftE_pureE", "liftE_throwE", "liftE_bindE" ]
  ]
  where
  effects name laws = Tuple (prefix <> name) (map (prefix <> _) laws)

-- | Rewrites programs to `handleE`, for proofs that involve `catchE`.
handling :: Array String
handling = map (prefix <> _) [ "bindE_handle", "catchE_handle", "pureE_handle", "throwE_handle", "handleE_same", "handleE_unit", "handleE_handle" ]

libraryModels :: String
libraryModels =
  """noncomputable section
opaque «PS-».model.World.spec : NonemptyType.{0}
opaque «PS-».model.Error.spec : NonemptyType.{0}
opaque «PS-».model.Other.spec : NonemptyType.{0}
abbrev «PS-».model.World : Type := «PS-».model.World.spec.type
abbrev «PS-».model.Error : Type := «PS-».model.Error.spec.type
instance : Nonempty «PS-».model.Error := «PS-».model.Error.spec.property
-- JavaScript can throw anything, not only errors.
inductive «PS-».model.Thrown where
  | error (e : «PS-».model.Error)
  | other (x : «PS-».model.Other.spec.type)
-- Running a program changes the world, and ends in a value or an exception, if it
-- ends. The type of exceptions differs because an `Aff` hands them on as they are.
inductive «PS-».model.Outcome (E A : Type) where
  | value (a : A) (w : «PS-».model.World)
  | thrown (e : E) (w : «PS-».model.World)
  | endless
structure «PS-».model.Run (E A : Type) where
  run : «PS-».model.World → «PS-».model.Outcome E A
abbrev «PS-».model.Effect (A : Type) : Type := «PS-».model.Run «PS-».model.Thrown A
abbrev «PS-».model.Aff (A : Type) : Type := «PS-».model.Run «PS-».model.Error A
def «PS-».model.forever {E A : Type} : «PS-».model.Run E A := ⟨fun _ => .endless⟩
instance {E A : Type} : Nonempty («PS-».model.Run E A) := ⟨«PS-».model.forever⟩
def «PS-».model.pureE {E A : Type} (a : A) : «PS-».model.Run E A := ⟨.value a⟩
def «PS-».model.throwE {E A : Type} (e : E) : «PS-».model.Run E A := ⟨.thrown e⟩
-- Goes on with one of two programs. Everything can be written with this, in one way
-- only, so simplifying decides which programs without conditions are the same.
def «PS-».model.handleE {E D A B : Type} (m : «PS-».model.Run E A) (f : A → «PS-».model.Run D B) (g : E → «PS-».model.Run D B) : «PS-».model.Run D B :=
  ⟨fun w => match m.run w with
    | .value a w => (f a).run w
    | .thrown e w => (g e).run w
    | .endless => .endless⟩
def «PS-».model.bindE {E A B : Type} (m : «PS-».model.Run E A) (f : A → «PS-».model.Run E B) : «PS-».model.Run E B := «PS-».model.handleE m f (fun e => «PS-».model.throwE e)
def «PS-».model.catchE {E D A : Type} (m : «PS-».model.Run E A) (f : E → «PS-».model.Run D A) : «PS-».model.Run D A := «PS-».model.handleE m (fun a => «PS-».model.pureE a) f
def «PS-».model.mapE {E A B : Type} (f : A → B) (m : «PS-».model.Run E A) : «PS-».model.Run E B := «PS-».model.bindE m (fun a => «PS-».model.pureE (f a))
-- `Aff` keeps what was thrown, and `catchException` makes an error of it.
opaque «PS-».model.otherAsError : «PS-».model.Other.spec.type → «PS-».model.Error
opaque «PS-».model.errorFromOther : «PS-».model.Other.spec.type → «PS-».model.Error
def «PS-».model.throwException {A : Type} (e : «PS-».model.Error) : «PS-».model.Effect A := «PS-».model.throwE (.error e)
def «PS-».model.catchException {A : Type} (f : «PS-».model.Error → «PS-».model.Effect A) (m : «PS-».model.Effect A) : «PS-».model.Effect A :=
  «PS-».model.catchE m (fun e => match e with | .error e => f e | .other x => f («PS-».model.errorFromOther x))
def «PS-».model.liftE {A : Type} (m : «PS-».model.Effect A) : «PS-».model.Aff A :=
  «PS-».model.catchE m (fun e => match e with | .error e => «PS-».model.throwE e | .other x => «PS-».model.throwE («PS-».model.otherAsError x))
def «PS-».model.foreachE {A : Type} (xs : List A) (f : A → «PS-».model.Effect Unit) : «PS-».model.Effect Unit := match xs with
  | [] => «PS-».model.pureE ()
  | x :: xs => «PS-».model.bindE (f x) (fun _ => «PS-».model.foreachE xs f)
def «PS-».model.forSteps (n : Nat) (i : Int32) (f : Int32 → «PS-».model.Effect Unit) : «PS-».model.Effect Unit := match n with
  | 0 => «PS-».model.pureE ()
  | n + 1 => «PS-».model.bindE (f i) (fun _ => «PS-».model.forSteps n (i + 1) f)
def «PS-».model.forE (low high : Int32) (f : Int32 → «PS-».model.Effect Unit) : «PS-».model.Effect Unit := «PS-».model.forSteps (high.toInt - low.toInt).toNat low f
section
variable {E D F A B C : Type}
theorem «PS-».model.bindE_handle (m : «PS-».model.Run E A) (f : A → «PS-».model.Run E B) : «PS-».model.bindE m f = «PS-».model.handleE m f (fun e => «PS-».model.throwE e) := rfl
theorem «PS-».model.catchE_handle (m : «PS-».model.Run E A) (f : E → «PS-».model.Run D A) : «PS-».model.catchE m f = «PS-».model.handleE m (fun a => «PS-».model.pureE a) f := rfl
theorem «PS-».model.pureE_handle (a : A) (f : A → «PS-».model.Run D B) (g : E → «PS-».model.Run D B) : «PS-».model.handleE («PS-».model.pureE a) f g = f a := rfl
theorem «PS-».model.throwE_handle (e : E) (f : A → «PS-».model.Run D B) (g : E → «PS-».model.Run D B) : «PS-».model.handleE («PS-».model.throwE e) f g = g e := rfl
theorem «PS-».model.handleE_same (m : «PS-».model.Run E A) : «PS-».model.handleE m (fun a => «PS-».model.pureE a) (fun e => «PS-».model.throwE e) = m := by
  rcases m with ⟨m⟩; simp only [«PS-».model.handleE, «PS-».model.pureE, «PS-».model.throwE]; congr; funext w; cases m w <;> rfl
theorem «PS-».model.handleE_unit (m : «PS-».model.Run E Unit) : «PS-».model.handleE m (fun _ => «PS-».model.pureE ()) (fun e => «PS-».model.throwE e) = m := «PS-».model.handleE_same m
theorem «PS-».model.handleE_handle (m : «PS-».model.Run E A) (f : A → «PS-».model.Run D B) (g : E → «PS-».model.Run D B) (h : B → «PS-».model.Run F C) (k : D → «PS-».model.Run F C) :
    «PS-».model.handleE («PS-».model.handleE m f g) h k = «PS-».model.handleE m (fun a => «PS-».model.handleE (f a) h k) (fun e => «PS-».model.handleE (g e) h k) := by
  rcases m with ⟨m⟩; simp only [«PS-».model.handleE]; congr; funext w; cases m w <;> rfl
theorem «PS-».model.pureE_bindE (a : A) (f : A → «PS-».model.Run E B) : «PS-».model.bindE («PS-».model.pureE a) f = f a := rfl
theorem «PS-».model.throwE_bindE (e : E) (f : A → «PS-».model.Run E B) : «PS-».model.bindE («PS-».model.throwE e) f = «PS-».model.throwE e := rfl
theorem «PS-».model.bindE_pureE (m : «PS-».model.Run E A) : «PS-».model.bindE m «PS-».model.pureE = m := «PS-».model.handleE_same m
theorem «PS-».model.bindE_pureE' (m : «PS-».model.Run E A) : «PS-».model.bindE m (fun a => «PS-».model.pureE a) = m := «PS-».model.handleE_same m
theorem «PS-».model.bindE_unit (m : «PS-».model.Run E Unit) : «PS-».model.bindE m (fun _ => «PS-».model.pureE ()) = m := «PS-».model.handleE_same m
theorem «PS-».model.bindE_bindE (m : «PS-».model.Run E A) (f : A → «PS-».model.Run E B) (g : B → «PS-».model.Run E C) :
    «PS-».model.bindE («PS-».model.bindE m f) g = «PS-».model.bindE m (fun a => «PS-».model.bindE (f a) g) := «PS-».model.handleE_handle ..
theorem «PS-».model.pureE_catchE (a : A) (f : E → «PS-».model.Run D A) : «PS-».model.catchE («PS-».model.pureE a) f = «PS-».model.pureE a := rfl
theorem «PS-».model.throwE_catchE (e : E) (f : E → «PS-».model.Run D A) : «PS-».model.catchE («PS-».model.throwE e) f = f e := rfl
theorem «PS-».model.catchE_throwE (m : «PS-».model.Run E A) : «PS-».model.catchE m «PS-».model.throwE = m := «PS-».model.handleE_same m
theorem «PS-».model.catchE_throwE' (m : «PS-».model.Run E A) : «PS-».model.catchE m (fun e => «PS-».model.throwE e) = m := «PS-».model.handleE_same m
theorem «PS-».model.catchE_catchE (m : «PS-».model.Run E A) (f : E → «PS-».model.Run D A) (g : D → «PS-».model.Run B A) :
    «PS-».model.catchE («PS-».model.catchE m f) g = «PS-».model.catchE m (fun e => «PS-».model.catchE (f e) g) := «PS-».model.handleE_handle ..
theorem «PS-».model.liftE_pureE (a : A) : «PS-».model.liftE («PS-».model.pureE a) = «PS-».model.pureE a := rfl
theorem «PS-».model.liftE_throwE (e : «PS-».model.Error) : «PS-».model.liftE (A := A) («PS-».model.throwE (.error e)) = «PS-».model.throwE e := rfl
theorem «PS-».model.liftE_bindE (m : «PS-».model.Effect A) (f : A → «PS-».model.Effect B) : «PS-».model.liftE («PS-».model.bindE m f) = «PS-».model.bindE («PS-».model.liftE m) (fun a => «PS-».model.liftE (f a)) := by
  simp only [«PS-».model.liftE, «PS-».model.bindE_handle, «PS-».model.catchE_handle, «PS-».model.handleE_handle, «PS-».model.pureE_handle, «PS-».model.throwE_handle]
  congr; funext e; cases e <;> rfl
end
-- Lets a program run itself again, forever if need be.
open Lean.Order in
instance «PS-».model.Outcome.order {E A : Type} : CCPO («PS-».model.Outcome E A) := inferInstanceAs (CCPO (FlatOrder («PS-».model.Outcome.endless : «PS-».model.Outcome E A)))
open Lean.Order in
instance «PS-».model.Run.order {E A : Type} : CCPO («PS-».model.Run E A) where
  rel x y := x.run ⊑ y.run
  rel_refl := PartialOrder.rel_refl
  rel_trans h h' := PartialOrder.rel_trans h h'
  rel_antisymm {x y} h h' := by cases x; cases y; congr; exact PartialOrder.rel_antisymm h h'
  has_csup {c} hc := by
    have hc' : chain (fun r => c ⟨r⟩) := fun x y hx hy => hc ⟨x⟩ ⟨y⟩ hx hy
    obtain ⟨s, hs⟩ := CCPO.has_csup hc'
    exact ⟨⟨s⟩, fun x => ⟨fun h y hy => (hs x.run).mp h y.run hy, fun h => (hs x.run).mpr (fun y hy => h ⟨y⟩ hy)⟩⟩
open Lean.Order in
theorem «PS-».model.handleE_monotone.{u} {E D A B : Type} {X : Sort u} [PartialOrder X] (m : X → «PS-».model.Run E A) (f : X → A → «PS-».model.Run D B) (g : X → E → «PS-».model.Run D B)
    (hm : monotone m) (hf : monotone f) (hg : monotone g) : monotone (fun x => «PS-».model.handleE (m x) (f x) (g x)) := by
  intro x y h w
  have same := hm x y h w
  simp only [«PS-».model.handleE]
  generalize (m x).run w = r at same ⊢
  generalize (m y).run w = r' at same ⊢
  cases same with
  | bot => exact .bot
  | refl => cases r with
    | value a w => exact hf x y h a w
    | thrown e w => exact hg x y h e w
    | endless => exact .refl
open Lean.Order in
@[partial_fixpoint_monotone] theorem «PS-».model.bindE_monotone.{u} {E A B : Type} {X : Sort u} [PartialOrder X] (m : X → «PS-».model.Run E A) (f : X → A → «PS-».model.Run E B)
    (hm : monotone m) (hf : monotone f) : monotone (fun x => «PS-».model.bindE (m x) (f x)) := «PS-».model.handleE_monotone m f _ hm hf (monotone_const _)
open Lean.Order in
@[partial_fixpoint_monotone] theorem «PS-».model.catchE_monotone.{u} {E D A : Type} {X : Sort u} [PartialOrder X] (m : X → «PS-».model.Run E A) (f : X → E → «PS-».model.Run D A)
    (hm : monotone m) (hf : monotone f) : monotone (fun x => «PS-».model.catchE (m x) (f x)) := «PS-».model.handleE_monotone m _ f hm (monotone_const _) hf
end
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
def «PS-».model.arrayMergeInto {A : Type} (first : A → A → Bool) (x : A) (rest : List A → List A) (ys : List A) : List A := match ys with
  | [] => x :: rest []
  | y :: ys => if first x y then x :: rest (y :: ys) else y :: «PS-».model.arrayMergeInto first x rest ys
def «PS-».model.arrayMerge {A : Type} (first : A → A → Bool) (xs : List A) : List A → List A := match xs with
  | [] => fun ys => ys
  | x :: xs => fun ys => «PS-».model.arrayMergeInto first x («PS-».model.arrayMerge first xs) ys
-- Halves the array and merges, as the JavaScript does. The number is at least how
-- often it can be halved.
def «PS-».model.arraySortSteps {A : Type} (first : A → A → Bool) (steps : Nat) (xs : List A) : List A := match steps with
  | 0 => xs
  | steps + 1 =>
    if xs.length < 2 then xs
    else «PS-».model.arrayMerge first («PS-».model.arraySortSteps first steps (xs.take (xs.length / 2))) («PS-».model.arraySortSteps first steps (xs.drop (xs.length / 2)))
def «PS-».model.arraySort {A O : Type} (compare : A → A → O) (toInt : O → Int32) (xs : List A) : List A :=
  «PS-».model.arraySortSteps (fun x y => !decide (0 < toInt (compare x y))) xs.length xs
theorem «PS-».model.arrayMerge_perm {A : Type} (first : A → A → Bool) (xs ys : List A) : («PS-».model.arrayMerge first xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    show («PS-».model.arrayMergeInto first x («PS-».model.arrayMerge first xs) ys).Perm _
    induction ys with
    | nil => exact (ih []).cons x
    | cons y ys ih2 =>
      rw [«PS-».model.arrayMergeInto]; split
      · exact (ih (y :: ys)).cons x
      · exact (ih2.cons y).trans List.perm_middle.symm
theorem «PS-».model.arraySortSteps_perm {A : Type} (first : A → A → Bool) (steps : Nat) (xs : List A) : («PS-».model.arraySortSteps first steps xs).Perm xs := by
  induction steps generalizing xs with
  | zero => exact List.Perm.refl _
  | succ steps ih =>
    rw [«PS-».model.arraySortSteps]; split
    · exact List.Perm.refl _
    · exact («PS-».model.arrayMerge_perm _ _ _).trans (by simpa using (ih (xs.take (xs.length / 2))).append (ih (xs.drop (xs.length / 2))))
theorem «PS-».model.arraySort_length {A O : Type} (compare : A → A → O) (toInt : O → Int32) (xs : List A) :
    («PS-».model.arraySort compare toInt xs).length = xs.length := («PS-».model.arraySortSteps_perm _ _ xs).length_eq
theorem «PS-».model.arraySort_any {A O : Type} (compare : A → A → O) (toInt : O → Int32) (xs : List A) (p : A → Bool) :
    («PS-».model.arraySort compare toInt xs).any p = xs.any p := by
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, «PS-».model.arraySort, («PS-».model.arraySortSteps_perm _ _ xs).mem_iff]
theorem «PS-».model.arraySort_all {A O : Type} (compare : A → A → O) (toInt : O → Int32) (xs : List A) (p : A → Bool) :
    («PS-».model.arraySort compare toInt xs).all p = xs.all p := by
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, «PS-».model.arraySort, («PS-».model.arraySortSteps_perm _ _ xs).mem_iff]
def «PS-».model.arrayNubByEq {A : Type} (same : A → A → Bool) (xs : List A) : List A :=
  xs.foldl (fun found x => if found.any (fun y => same y x) then found else found ++ [x]) []
def «PS-».model.arrayDeleteBy {A : Type} (same : A → A → Bool) (x : A) (xs : List A) : List A := match xs with
  | [] => []
  | y :: xs => if same x y then xs else y :: «PS-».model.arrayDeleteBy same x xs
def «PS-».model.arrayNubSorted {A O : Type} (compare : A → A → O) (toInt : O → Int32) (last : A) (xs : List (Int32 × A)) : List (Int32 × A) := match xs with
  | [] => []
  | x :: xs =>
    if toInt (compare last x.2) = 0 then «PS-».model.arrayNubSorted compare toInt last xs
    else x :: «PS-».model.arrayNubSorted compare toInt x.2 xs
def «PS-».model.arrayNubBy {A O : Type} (toInt : O → Int32) (compare : A → A → O) (xs : List A) : List A :=
  match «PS-».model.arraySort (fun x y => compare x.2 y.2) toInt (xs.mapIdx (fun i x => (Int32.ofNat i, x))) with
  | [] => []
  | x :: xs => («PS-».model.arraySort (fun x y => (x.1, y.1)) (fun o => if o.1 < o.2 then -1 else if o.1 = o.2 then 0 else 1)
      (x :: «PS-».model.arrayNubSorted compare toInt x.2 (x :: xs))).map Prod.snd
def «PS-».model.arrayGroupFrom {A : Type} (same : A → A → Bool) (first : A) (xs : List A) : List A × List (List A) := match xs with
  | [] => ([], [])
  | x :: xs =>
    if same first x then (x :: («PS-».model.arrayGroupFrom same first xs).1, («PS-».model.arrayGroupFrom same first xs).2)
    else ([], (x :: («PS-».model.arrayGroupFrom same x xs).1) :: («PS-».model.arrayGroupFrom same x xs).2)
def «PS-».model.arrayGroupBy {A : Type} (same : A → A → Bool) (xs : List A) : List (List A) := match xs with
  | [] => []
  | x :: xs => (x :: («PS-».model.arrayGroupFrom same x xs).1) :: («PS-».model.arrayGroupFrom same x xs).2
def «PS-».model.arrayIntersperse {A : Type} (sep : A) (xs : List A) : List A := match xs with
  | [] => []
  | [x] => [x]
  | x :: xs => x :: sep :: «PS-».model.arrayIntersperse sep xs
def «PS-».model.arrayFindMap {A : Type} {M : Type → Type} {B : Type} (nothing : {C : Type} → M C) (isJust : {C : Type} → M C → Bool) (f : A → M B) (xs : List A) : M B :=
  match xs with
  | [] => nothing
  | x :: xs => if isJust (f x) then f x else «PS-».model.arrayFindMap nothing isJust f xs
def «PS-».model.arrayFindLastIndex {A B : Type} (just : Int32 → B) (nothing : B) (f : A → Bool) (xs : List A) : B :=
  match xs.reverse.findIdx? f with
    | some i => just (Int32.ofNat (xs.length - 1 - i))
    | none => nothing
def «PS-».model.arrayScanl {A B : Type} (f : B → A → B) (b : B) (xs : List A) : List B := match xs with
  | [] => []
  | x :: xs => f b x :: «PS-».model.arrayScanl f (f b x) xs
def «PS-».model.arrayScanr {A B : Type} (f : A → B → B) (b : B) (xs : List A) : List B := match xs with
  | [] => []
  | x :: xs => f x (xs.foldr f b) :: «PS-».model.arrayScanr f b xs
def «PS-».model.arrayFromFoldable {F : Type → Type} {A : Type} (foldr : {B : Type} → (A → B → B) → B → F A → B) (xs : F A) : List A :=
  foldr List.cons [] xs
-- Out of bounds is an exception, and the type doesn't say so.
opaque «PS-».model.charMissing : UInt16
def «PS-».model.charAtUnsafe (i : Int32) (s : List UInt16) : UInt16 := if i < 0 then «PS-».model.charMissing else s[i.toInt.toNat]?.getD «PS-».model.charMissing
def «PS-».model.charOnly (s : List UInt16) : UInt16 := match s with
  | [c] => c
  | _ => «PS-».model.charMissing
def «PS-».model.charAt {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (i : Int32) (s : List UInt16) : M UInt16 :=
  if i < 0 then nothing else match s[i.toInt.toNat]? with
    | some c => just c
    | none => nothing
def «PS-».model.toChar {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (s : List UInt16) : M UInt16 :=
  match s with
  | [c] => just c
  | _ => nothing
def «PS-».model.stringCountPrefix (p : UInt16 → Bool) (s : List UInt16) : Int32 := Int32.ofNat (s.takeWhile p).length
def «PS-».model.stringFind (p s : List UInt16) : Option Nat := match s with
  | [] => if p = [] then some 0 else none
  | c :: s => if p.isPrefixOf (c :: s) then some 0 else («PS-».model.stringFind p s).map (· + 1)
def «PS-».model.stringFindLast (p s : List UInt16) : Option Nat := match s with
  | [] => if p = [] then some 0 else none
  | c :: s => match «PS-».model.stringFindLast p s with
    | some i => some (i + 1)
    | none => if p.isPrefixOf (c :: s) then some 0 else none
def «PS-».model.stringIndex {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (i : Option Nat) : M Int32 :=
  match i with
  | some i => just (Int32.ofNat i)
  | none => nothing
def «PS-».model.stringIndexOf {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (p s : List UInt16) : M Int32 :=
  «PS-».model.stringIndex just nothing («PS-».model.stringFind p s)
def «PS-».model.stringIndexOfFrom {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (p : List UInt16) (start : Int32) (s : List UInt16) : M Int32 :=
  if start < 0 ∨ s.length < start.toInt.toNat then nothing
  else «PS-».model.stringIndex just nothing ((«PS-».model.stringFind p (s.drop start.toInt.toNat)).map (start.toInt.toNat + ·))
def «PS-».model.stringLastIndexOf {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (p s : List UInt16) : M Int32 :=
  «PS-».model.stringIndex just nothing («PS-».model.stringFindLast p s)
def «PS-».model.stringLastIndexOfFrom {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (p : List UInt16) (start : Int32) (s : List UInt16) : M Int32 :=
  «PS-».model.stringIndex just nothing («PS-».model.stringFindLast p (s.take (start.toInt.toNat + p.length)))
def «PS-».model.stringSplitFrom (p : List UInt16) (skip : Nat) (s : List UInt16) : List (List UInt16) := match s, skip with
  | [], _ => [[]]
  | _ :: s, skip + 1 => «PS-».model.stringSplitFrom p skip s
  | c :: s, 0 =>
    if p.isPrefixOf (c :: s) then [] :: «PS-».model.stringSplitFrom p (p.length - 1) s
    else match «PS-».model.stringSplitFrom p 0 s with
      | [] => [[c]]
      | part :: parts => (c :: part) :: parts
def «PS-».model.stringSplit (p s : List UInt16) : List (List UInt16) :=
  if p = [] then s.map (fun c => [c]) else «PS-».model.stringSplitFrom p 0 s
def «PS-».model.stringJoin (sep : List UInt16) (parts : List (List UInt16)) : List UInt16 := match parts with
  | [] => []
  | [part] => part
  | part :: parts => part ++ sep ++ «PS-».model.stringJoin sep parts
-- A `$` in a replacement can mean something else.
opaque «PS-».model.stringReplaceSpecial : Bool → List UInt16 → List UInt16 → List UInt16 → List UInt16
def «PS-».model.stringReplace (p r s : List UInt16) : List UInt16 :=
  if r.contains 36 then «PS-».model.stringReplaceSpecial false p r s
  else match «PS-».model.stringFind p s with
    | some i => s.take i ++ r ++ s.drop (i + p.length)
    | none => s
def «PS-».model.stringReplaceAllFrom (p r : List UInt16) (skip : Nat) (s : List UInt16) : List UInt16 := match s, skip with
  | [], _ => []
  | _ :: s, skip + 1 => «PS-».model.stringReplaceAllFrom p r skip s
  | c :: s, 0 => if p.isPrefixOf (c :: s) then r ++ «PS-».model.stringReplaceAllFrom p r (p.length - 1) s else c :: «PS-».model.stringReplaceAllFrom p r 0 s
def «PS-».model.stringReplaceAll (p r s : List UInt16) : List UInt16 :=
  if r.contains 36 then «PS-».model.stringReplaceSpecial true p r s
  else if p = [] then r ++ s.flatMap (fun c => c :: r)
  else «PS-».model.stringReplaceAllFrom p r 0 s
def «PS-».model.isSpace (c : UInt16) : Bool :=
  (9 ≤ c && c ≤ 13) || c == 32 || c == 160 || c == 0x1680 || (0x2000 ≤ c && c ≤ 0x200A) || c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F || c == 0x3000 || c == 0xFEFF
def «PS-».model.stringTrim (s : List UInt16) : List UInt16 :=
  ((s.dropWhile «PS-».model.isSpace).reverse.dropWhile «PS-».model.isSpace).reverse
-- Text as whole characters, where one can take two code units.
def «PS-».model.stringPoints (s : List UInt16) : List (List UInt16) := match s with
  | [] => []
  | [a] => [[a]]
  | a :: b :: s =>
    if 0xD800 ≤ a ∧ a ≤ 0xDBFF ∧ 0xDC00 ≤ b ∧ b ≤ 0xDFFF then [a, b] :: «PS-».model.stringPoints s
    else [a] :: «PS-».model.stringPoints (b :: s)
opaque «PS-».model.pointMissing : Int32
def «PS-».model.pointAt0 (s : List UInt16) : Int32 := match s with
  | [] => «PS-».model.pointMissing
  | [a] => Int32.ofNat a.toNat
  | a :: b :: _ =>
    if 0xD800 ≤ a ∧ a ≤ 0xDBFF ∧ 0xDC00 ≤ b ∧ b ≤ 0xDFFF then Int32.ofNat ((a.toNat - 0xD800) * 0x400 + (b.toNat - 0xDC00) + 0x10000)
    else Int32.ofNat a.toNat
def «PS-».model.pointAt {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (at0 : List UInt16 → Int32) (i : Int32) (s : List UInt16) : M Int32 :=
  if i < 0 then nothing else match («PS-».model.stringPoints s)[i.toInt.toNat]? with
    | some p => just (at0 p)
    | none => nothing
def «PS-».model.pointCountPrefix (at0 : List UInt16 → Int32) (p : Int32 → Bool) (s : List UInt16) : Int32 :=
  Int32.ofNat ((«PS-».model.stringPoints s).takeWhile (fun c => p (at0 c))).length
def «PS-».model.pointTake (n : Int32) (s : List UInt16) : List UInt16 := ((«PS-».model.stringPoints s).take n.toInt.toNat).flatten
def «PS-».model.digit (n : Nat) : UInt16 := if n < 10 then (48 + n).toUInt16 else (87 + n).toUInt16
def «PS-».model.showControl (c : UInt16) : List UInt16 :=
  if c = 7 then [97] else if c = 8 then [98] else if c = 12 then [102] else if c = 10 then [110]
  else if c = 13 then [114] else if c = 9 then [116] else if c = 11 then [118]
  else (toString c.toNat).toList.map (fun d => d.toNat.toUInt16)
def «PS-».model.showChar (c : UInt16) : List UInt16 :=
  if c < 32 ∨ c = 127 then [39, 92] ++ «PS-».model.showControl c ++ [39]
  else if c = 39 ∨ c = 92 then [39, 92, c, 39] else [39, c, 39]
def «PS-».model.showStringFrom (s : List UInt16) : List UInt16 := match s with
  | [] => [34]
  | c :: s =>
    if c = 34 ∨ c = 92 then 92 :: c :: «PS-».model.showStringFrom s
    else if c < 32 ∨ c = 127 then
      92 :: «PS-».model.showControl c
        ++ (if ¬(7 ≤ c ∧ c ≤ 13) ∧ s.head?.any (fun d => decide (48 ≤ d ∧ d ≤ 57)) then [92, 38] else [])
        ++ «PS-».model.showStringFrom s
    else c :: «PS-».model.showStringFrom s
def «PS-».model.showString (s : List UInt16) : List UInt16 := 34 :: «PS-».model.showStringFrom s
def «PS-».model.showArray {A : Type} (f : A → List UInt16) (xs : List A) : List UInt16 := [91] ++ «PS-».model.stringJoin [44] (xs.map f) ++ [93]
-- JavaScript has two zeros, and `0 / -5` is the other one.
opaque «PS-».model.zeroOf : Int32 → { x : Float // (x == 0.0) = true } := fun _ => ⟨0.0, by decide +kernel⟩
def «PS-».model.toNumber (n : Int32) : Float := if n = 0 then («PS-».model.zeroOf n).val else n.toFloat
theorem «PS-».model.zeroOf_eq (n : Int32) : ((«PS-».model.zeroOf n).val == 0.0) = true := («PS-».model.zeroOf n).property
theorem «PS-».model.zeroOf_eq' (n : Int32) : ((«PS-».model.zeroOf n).val == 0) = true := («PS-».model.zeroOf n).property
def «PS-».model.fromNumber {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (x : Float) : M Int32 :=
  if x.toInt32.toFloat == x then just x.toInt32 else nothing
def «PS-».model.quot (x y : Int32) : Int32 := Int32.ofInt (x.toInt.tdiv y.toInt)
opaque «PS-».model.remZero : Int32 → Int32
def «PS-».model.rem (x y : Int32) : Int32 := if y = 0 then «PS-».model.remZero x else Int32.ofInt (x.toInt.tmod y.toInt)
opaque «PS-».model.powLarge : Int32 → Int32 → Int32
def «PS-».model.pow (x y : Int32) : Int32 :=
  if 0 ≤ y ∧ (x.toInt.natAbs ≤ 1 ∨ y ≤ 53) ∧ (x.toInt ^ y.toInt.toNat).natAbs ≤ 9007199254740992 then Int32.ofInt (x.toInt ^ y.toInt.toNat) else «PS-».model.powLarge x y
opaque «PS-».model.shiftLarge : Int32 → Int32
def «PS-».model.zshr (x y : Int32) : Int32 :=
  if x < 0 ∧ y &&& 31 = 0 then «PS-».model.shiftLarge x else (x.toUInt32 >>> (y &&& 31).toUInt32).toInt32
def «PS-».model.showDigits (radix fuel n : Nat) : List UInt16 := match fuel with
  | 0 => []
  | fuel + 1 => if n < radix then [«PS-».model.digit n] else «PS-».model.showDigits radix fuel (n / radix) ++ [«PS-».model.digit (n % radix)]
opaque «PS-».model.radixInvalid : Int32 → Int32 → List UInt16
def «PS-».model.showIntAs (radix n : Int32) : List UInt16 :=
  if radix < 2 ∨ 36 < radix then «PS-».model.radixInvalid radix n
  else (if n < 0 then [45] else []) ++ «PS-».model.showDigits radix.toInt.toNat 40 n.toInt.natAbs
def «PS-».model.readDigit (c : UInt16) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c.toNat - 48) else if 97 ≤ c ∧ c ≤ 122 then some (c.toNat - 87) else if 65 ≤ c ∧ c ≤ 90 then some (c.toNat - 55) else none
def «PS-».model.readDigits (radix sum : Nat) (s : List UInt16) : Option Nat := match s with
  | [] => some sum
  | c :: s => match «PS-».model.readDigit c with
    | some d => if d < radix then «PS-».model.readDigits radix (sum * radix + d) s else none
    | none => none
def «PS-».model.readInt (radix : Nat) (s : List UInt16) : Option Int := match s with
  | [] => none
  | c :: s =>
    if c = 43 ∨ c = 45 then (if s = [] then none else («PS-».model.readDigits radix 0 s).map (fun n : Nat => if c = 45 then -(n : Int) else n))
    else («PS-».model.readDigits radix 0 (c :: s)).map (fun n : Nat => (n : Int))
opaque «PS-».model.radixInvalidRead : Int32 → List UInt16 → Bool
def «PS-».model.fromStringAs {M : Type → Type} (just : {C : Type} → C → M C) (nothing : {C : Type} → M C) (radix : Int32) (s : List UInt16) : M Int32 :=
  if radix < 2 ∨ 36 < radix then (if «PS-».model.radixInvalidRead radix s then nothing else just («PS-».model.remZero radix))
  else match «PS-».model.readInt radix.toInt.toNat s with
    | some n => if -2147483648 ≤ n ∧ n ≤ 2147483647 then just (Int32.ofInt n) else nothing
    | none => nothing
-- Numbers from 2^53 on are whole already.
def «PS-».model.numberFloor (x : Float) : Float :=
  if decide (-9007199254740992.0 ≤ x) && decide (x ≤ 9007199254740992.0) then
    (if x.toInt64.toFloat == x then x else if x.toInt64.toFloat < x then x.toInt64.toFloat else x.toInt64.toFloat - 1.0)
  else x
def «PS-».model.numberCeil (x : Float) : Float := -«PS-».model.numberFloor (-x)
def «PS-».model.numberTrunc (x : Float) : Float := if x < 0.0 then «PS-».model.numberCeil x else «PS-».model.numberFloor x
def «PS-».model.numberRound (x : Float) : Float :=
  if x < 0.0 && decide (-0.5 ≤ x) then -0.0
  else if 0.5 ≤ x - «PS-».model.numberFloor x then «PS-».model.numberFloor x + 1.0 else «PS-».model.numberFloor x
"""
