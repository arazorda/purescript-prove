-- | Ways to take expressions apart and to change them.
module PursProve.Expr
  ( abstract
  , applyTo
  , beta
  , freeLocals
  , globals
  , mentions
  , patternVars
  , rewrite
  , rewriteOnce
  , settle
  , spine
  , substitute
  ) where

import Prelude

import Data.Array (all, any, concatMap, deleteAt, elem, filter, findIndex, head, mapWithIndex, nub, null, snoc, uncons, updateAt, zip, zipWith, (!!), (:))
import Data.Array as Array
import Data.Foldable (foldl, sum)
import Data.Maybe (Maybe(..), fromMaybe, fromMaybe', isJust, maybe)
import Data.Tuple (Tuple(..), snd)
import PursProve.CoreFn (Binder(..), Body(..), Expr(..), Literal(..), Pos, QName(..), exprPos)

spine :: Expr -> { head :: Expr, args :: Array Expr }
spine = go []
  where
  go args = case _ of
    App _ _ f a -> go (a : args) f
    head -> { head, args }

applyTo :: Pos -> Expr -> Array Expr -> Expr
applyTo pos = foldl (App pos false)

abstract :: Pos -> Array String -> Expr -> Expr
abstract pos names body = Array.foldr (Abs pos) body names

-- | Rewrites top down wherever the function answers, and inside what it answers.
rewrite :: (Expr -> Maybe Expr) -> Expr -> Expr
rewrite f e = inside (rewrite f) (fromMaybe e (f e))

-- | Rewrites wherever the function answers, but not inside that.
rewriteOnce :: (Expr -> Maybe Expr) -> Expr -> Expr
rewriteOnce f e = fromMaybe' (\_ -> inside (rewriteOnce f) e) (f e)

inside :: (Expr -> Expr) -> Expr -> Expr
inside go = case _ of
  Lit p l -> Lit p case l of
    ArrayLit xs -> ArrayLit (map go xs)
    RecordLit fs -> RecordLit (map (map go) fs)
    other -> other
  App p s a b -> App p s (go a) (go b)
  Abs p x b -> Abs p x (go b)
  Let p gs b -> Let p (map (\g -> g { binds = map (\i -> i { expr = go i.expr }) g.binds }) gs) (go b)
  Case p ss alts -> Case p (map go ss) (map (\a -> a { body = inBody go a.body }) alts)
  Accessor p l e -> Accessor p l (go e)
  Update p e fs -> Update p (go e) (map (map go) fs)
  e -> e

inBody :: (Expr -> Expr) -> Body -> Body
inBody f = case _ of
  Plain e -> Plain (f e)
  Guarded gs -> Guarded (map (\g -> { guard: f g.guard, expr: f g.expr }) gs)

-- | Passes arguments to a function, by putting them in its body. The tag must be new,
-- | because it keeps the names inside the function apart from those around it.
beta :: String -> Expr -> Array Expr -> Expr
beta tag f args = go (rename f) args
  where
  go e xs = case e, uncons xs of
    Abs _ x body, Just { head, tail } -> go (substitute x head body) tail
    _, Nothing -> e
    _, _ -> applyTo (exprPos e) e xs
  new x = x <> "'" <> tag
  rename e = case e of
    Local p x -> Local p (new x)
    Lit p (ArrayLit xs) -> Lit p (ArrayLit (map rename xs))
    Lit p (RecordLit fs) -> Lit p (RecordLit (map (map rename) fs))
    Lit _ _ -> e
    App p flag a b -> App p flag (rename a) (rename b)
    Abs p x b -> Abs p (new x) (rename b)
    Let p gs b -> Let p (map (\g -> g { binds = map (\i -> i { name = new i.name, expr = rename i.expr }) g.binds }) gs) (rename b)
    Case p ss alts -> Case p (map rename ss) (map (\a -> { binders: map binder a.binders, body: inBody rename a.body }) alts)
    Accessor p l x -> Accessor p l (rename x)
    Update p x fs -> Update p (rename x) (map (map rename) fs)
    Global _ _ -> e
    Constructor _ _ _ -> e
  binder = case _ of
    VarBinder x -> VarBinder (new x)
    NamedBinder x b -> NamedBinder (new x) (binder b)
    CtorBinder c t bs -> CtorBinder c t (map binder bs)
    LitBinder (ArrayLit bs) -> LitBinder (ArrayLit (map binder bs))
    LitBinder (RecordLit fs) -> LitBinder (RecordLit (map (map binder) fs))
    b -> b

-- | Safe without renaming, because the compiler gives every local its own name.
substitute :: String -> Expr -> Expr -> Expr
substitute name e = rewrite case _ of
  Local _ x | x == name -> Just e
  _ -> Nothing

children :: Expr -> Array Expr
children = case _ of
  Lit _ (ArrayLit xs) -> xs
  Lit _ (RecordLit fs) -> map snd fs
  App _ _ a b -> [ a, b ]
  Abs _ _ b -> [ b ]
  Let _ gs b -> snoc (concatMap (map _.expr <<< _.binds) gs) b
  Case _ ss alts -> ss <> concatMap (bodyOf <<< _.body) alts
  Accessor _ _ e -> [ e ]
  Update _ e fs -> e : map snd fs
  _ -> []
  where
  bodyOf = case _ of
    Plain e -> [ e ]
    Guarded gs -> concatMap (\g -> [ g.guard, g.expr ]) gs

-- | Every definition an expression refers to, including the constructors it matches on.
globals :: Expr -> Array QName
globals = nub <<< go
  where
  go e = case e of
    Global _ n -> [ n ]
    Case _ _ alts -> concatMap (concatMap ctors <<< _.binders) alts <> concatMap go (children e)
    _ -> concatMap go (children e)
  ctors = case _ of
    NamedBinder _ b -> ctors b
    CtorBinder n _ bs -> n : concatMap ctors bs
    LitBinder (ArrayLit bs) -> concatMap ctors bs
    LitBinder (RecordLit fs) -> concatMap (ctors <<< snd) fs
    _ -> []

mentions :: Array QName -> Expr -> Boolean
mentions names e = Array.any (\n -> elem n names) (globals e)

patternVars :: Binder -> Array String
patternVars = case _ of
  VarBinder x -> [ x ]
  NamedBinder x b -> x : patternVars b
  CtorBinder _ _ bs -> concatMap patternVars bs
  LitBinder (ArrayLit bs) -> concatMap patternVars bs
  LitBinder (RecordLit fs) -> concatMap (patternVars <<< snd) fs
  _ -> []

-- | The locals an expression takes from around it.
freeLocals :: Expr -> Array String
freeLocals = nub <<< go
  where
  without names = filter (\x -> not (elem x names))
  go e = case e of
    Local _ x -> [ x ]
    Abs _ x b -> without [ x ] (go b)
    Let _ gs b -> fromLet gs b
    Case _ ss alts -> concatMap go ss <> concatMap (\a -> without (concatMap patternVars a.binders) (fromBody a.body)) alts
    _ -> concatMap go (children e)
  fromLet gs b = case uncons gs of
    Nothing -> go b
    Just { head, tail } ->
      let
        names = map _.name head.binds
        found = concatMap (go <<< _.expr) head.binds
      in
        (if head.recursive then without names found else found) <> without names (fromLet tail b)
  fromBody = case _ of
    Plain e -> go e
    Guarded gs -> concatMap (\g -> go g.guard <> go g.expr) gs

-- | Undoes the names the compiler makes up for what a `case` looks at, so that it
-- | is plain which argument a pattern or a guard is about.
settle :: Expr -> Expr
settle = rewrite step
  where
  step = case _ of
    Let p groups body | Just { head: { recursive: false, binds: [ b ] }, tail } <- uncons groups ->
      let
        rest = if null tail then body else Let p tail body
      in
        case rest of
          Case _ scrutinees _
            | any (isLocal b.name) scrutinees && uses b.name rest == 1 -> again (substitute b.name b.expr rest)
          _ -> Nothing
    Case p scrutinees alts | any (named scrutinees) alts ->
      again (Case p scrutinees (map (\alt -> foldl unname (alt { binders = [] }) (zip scrutinees alt.binders)) alts))
    -- What no alternative looks at doesn't matter.
    Case p scrutinees alts | Just i <- findIndex (\at -> all (ignores at) alts) (mapWithIndex const scrutinees) ->
      again (Case p (without i scrutinees) (map (\alt -> alt { binders = without i alt.binders }) alts))
    -- Nor can Lean match on a number or a string, so those become guards.
    Case p scrutinees alts | Just at <- findIndex (\i -> all (comparesOrIgnores (scrutinees !! i) i) alts) (mapWithIndex const scrutinees) ->
      again (Case p scrutinees (map (compared p scrutinees at) alts))
    Case _ [] alts | Just { body: Plain e } <- head alts -> Just e
    -- What isn't true is false.
    Case p [ s ] [ yes@{ binders: [ LitBinder (BoolLit b) ] }, no@{ binders: [ NullBinder ] } ] ->
      Just (Case p [ s ] [ yes, no { binders = [ LitBinder (BoolLit (not b)) ] } ])
    _ -> Nothing
  ignores i alt = maybe false isNull (alt.binders !! i)
  comparesOrIgnores s at alt = case s, alt.binders !! at of
    Just (Local _ _), Just (LitBinder l) -> isJust (equality l)
    _, b -> maybe false isNull b
  isNull = case _ of
    NullBinder -> true
    _ -> false

  compared p scrutinees at alt = case scrutinees !! at, alt.binders !! at of
    Just s, Just (LitBinder l) | Just { instance_, lit } <- equality l ->
      let
        test = applyTo p (Global p (QName "Data.Eq" "eq")) [ Global p (QName "Data.Eq" instance_), s, Lit p lit ]
        both x = applyTo p (Global p (QName "Data.HeytingAlgebra" "conj")) [ Global p (QName "Data.HeytingAlgebra" "heytingAlgebraBoolean"), test, x ]
      in
        { binders: fromMaybe alt.binders (updateAt at NullBinder alt.binders)
        , body: Guarded case alt.body of
            Plain e -> [ { guard: test, expr: e } ]
            Guarded gs -> map (\g -> g { guard = both g.guard }) gs
        }
    _, _ -> alt

  equality :: Literal Binder -> Maybe { instance_ :: String, lit :: Literal Expr }
  equality = case _ of
    IntLit n -> Just { instance_: "eqInt", lit: IntLit n }
    NumberLit n -> Just { instance_: "eqNumber", lit: NumberLit n }
    StringLit x -> Just { instance_: "eqString", lit: StringLit x }
    CharLit c -> Just { instance_: "eqChar", lit: CharLit c }
    _ -> Nothing

  without :: forall a. Int -> Array a -> Array a
  without i xs = fromMaybe xs (deleteAt i xs)
  named scrutinees alt = any identity (zipWith (\s b -> isJust (renames s b)) scrutinees alt.binders)
  again e = Just (fromMaybe e (step e))

  renames s b = case s, b of
    Local _ _, VarBinder y -> Just { name: y, binder: NullBinder }
    Local _ _, NamedBinder y inner -> Just { name: y, binder: inner }
    _, _ -> Nothing

  unname alt (Tuple s b) = case renames s b of
    Just r -> { binders: snoc alt.binders r.binder, body: inBody (substitute r.name s) alt.body }
    Nothing -> alt { binders = snoc alt.binders b }

  isLocal x = case _ of
    Local _ y -> x == y
    _ -> false

uses :: String -> Expr -> Int
uses x e = case e of
  Local _ y | x == y -> 1
  _ -> sum (map (uses x) (children e))
