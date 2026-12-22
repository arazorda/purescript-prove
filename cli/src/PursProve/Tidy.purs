-- | Undoes what the compiler does to share code, so that goals are readable and
-- | recursion can be seen to end.
module PursProve.Tidy (tidy) where

import Prelude

import Data.Array (all, elem, filter, foldl, length, mapWithIndex, uncons, zip)
import Data.Array as Array
import Data.Map as Map
import Data.Maybe (Maybe(..), isNothing, maybe)
import Data.Tuple (Tuple(..))
import PursProve.CoreFn (Binder(..), Expr(..), Literal(..), QName(..), apply', everything, global, rewrite, spine, substitute)
import PursProve.Env (Env, typeOf)
import PursProve.RecordInstances as RecordInstances

tidy :: Env -> Expr -> Expr
tidy env = rewrite settle <<< rewrite simplify <<< rewrite inline
  where
  -- The compiler names instance applications (`eq1 = eq dictEq`) to share them.
  inline e = case e of
    Let { recursive: false, binds: [ b ] } rest | b.dictionary -> substitute b.name b.expr rest
    Global _ name | Just { binds: [ b ] } <- Map.lookup name env.groups, b.dictionary, isNothing (typeOf name env) -> rewrite inline b.expr
    _ -> e

simplify :: Expr -> Expr
simplify e = case spine e of
  -- What a line of `do` without an arrow means.
  { head: Global pos (QName "Control.Bind" "discard"), args: [ Global _ (QName "Control.Bind" "discardUnit") ] } -> Global pos (QName "Control.Bind" "bind")
  -- Calling an uncurried function is calling it; `Fn0 a` is `Unit -> a`.
  { head: Global _ (QName "Data.Function.Uncurried" "runFn0"), args } -> case uncons args of
    Just { head, tail } -> apply' (App head (global "Data.Unit" "unit")) tail
    Nothing -> e
  { head: Global _ (QName home _), args } | home == "Data.Function.Uncurried" || home == "Effect.Uncurried" -> case uncons args of
    Just { head, tail } -> apply' head tail
    Nothing -> e
  -- Lean can't tell that the functors in its type are functions.
  { head: Global _ (QName "Data.Newtype" "alaF"), args: [ _, _, _, _, _, f ] } -> apply' (global "Safe.Coerce" "coerce") [ global "Prim" "undefined", f ]
  _ -> RecordInstances.named e

-- | Undoes the names for what a `case` looks at, so that it is plain which argument a
-- | pattern or a guard is about.
settle :: Expr -> Expr
settle = case _ of
  Let { recursive: false, binds: [ b ] } rest@(Case scrutinees _)
    | elem (Local b.name) scrutinees, length (filter (_ == Local b.name) (everything rest)) == 1 -> settle (substitute b.name b.expr rest)
  Case scrutinees alts ->
    let
      settled = map (\alt -> foldl column alt { binders = [] } (zip scrutinees alt.binders)) alts
      -- What no alternative looks at doesn't matter.
      used = filter (\i -> not (all (\alt -> Array.index alt.binders i == Just NullBinder) settled)) (mapWithIndex const scrutinees)

      keep :: forall a. Array a -> Array a
      keep xs = Array.mapMaybe (Array.index xs) used
    in
      case keep scrutinees, map (\alt -> alt { binders = keep alt.binders }) settled of
        [], alts' | Just { head: { bodies: [ { guard: Nothing, expr } ] } } <- uncons alts' -> expr
        kept, alts' -> Case kept alts'
  e -> e
  where
  column alt (Tuple scrutinee binder) = case scrutinee, binder of
    Local _, VarBinder x -> column (named x) (Tuple scrutinee NullBinder)
    Local _, NamedBinder x inner -> column (named x) (Tuple scrutinee inner)
    -- Lean can't match on a number or a string, so those become guards.
    Local _, LitBinder l | Just test <- equals scrutinee l ->
      alt { binders = Array.snoc alt.binders NullBinder, bodies = map (\b -> b { guard = Just (maybe test (both test) b.guard) }) alt.bodies }
    _, _ -> alt { binders = Array.snoc alt.binders binder }
    where
    named x = alt { bodies = map (\b -> { guard: substitute x scrutinee <$> b.guard, expr: substitute x scrutinee b.expr }) alt.bodies }

  equals :: Expr -> Literal Binder -> Maybe Expr
  equals scrutinee = case _ of
    IntLit n -> test "eqInt" (IntLit n)
    NumberLit n -> test "eqNumber" (NumberLit n)
    StringLit s -> test "eqString" (StringLit s)
    CharLit c -> test "eqChar" (CharLit c)
    _ -> Nothing
    where
    test instance_ l = Just (apply' (global "Data.Eq" "eq") [ global "Data.Eq" instance_, scrutinee, Lit l ])
  both a b = apply' (global "Data.HeytingAlgebra" "conj") [ global "Data.HeytingAlgebra" "heytingAlgebraBoolean", a, b ]
