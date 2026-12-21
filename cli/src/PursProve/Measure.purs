-- | Finds what shrinks when a function calls itself. Lean sees that by itself when
-- | it is part of a data type, but not when an `Int` counts down or up, or when an
-- | array gets shorter.
-- |
-- | These are only guesses. Lean checks that each one really shrinks.
module PursProve.Measure
  ( Measure(..)
  , Param
  , helpersOf
  , isStructural
  , measures
  ) where

import Prelude

import Data.Array (all, any, concat, concatMap, elem, index, mapMaybe, mapWithIndex, null)
import Data.Array as Array
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), maybe)
import Data.Tuple (Tuple(..), snd)
import PursProve.CoreFn (Binder(..), Body(..), Expr(..), Literal(..), QName(..), noPos)
import PursProve.Docs (Ty(..))
import PursProve.Expr (freeLocals, globals, patternVars, spine)

type Param = { name :: String, type_ :: Ty }

data Measure
  -- | How far the first is from the second, plus a constant. It counts round the
  -- | whole range of `Int`, as the subtraction itself does.
  = Down String (Maybe Expr) Int
  | Up String Expr Int
  -- | The number itself, when it is positive.
  | Size String
  | Length String
  -- | How big these pieces of data are together.
  | Total (Array String)
  -- | What Lean finds, when it is told what the function has looked at.
  | Auto

type Call = { args :: Array Expr, smaller :: Array String, tests :: Array Expr }

-- | Whether every call is on a part of an argument, which Lean sees by itself.
isStructural :: Array QName -> Array Param -> Expr -> Boolean
isStructural group params body =
  if Array.length group > 1 then all (\c -> any (isPart c) c.args) calls
  else null calls || any (\i -> all (\c -> maybe false (isPart c) (index c.args i)) calls) (mapWithIndex const params)
  where
  calls = callsIn group (map _.name params) body

isPart :: Call -> Expr -> Boolean
isPart c = case _ of
  Local _ x -> elem x c.smaller
  _ -> false

-- | Functions that make an argument of a recursive call, which may shrink it.
helpersOf :: Array QName -> Array Param -> Expr -> Array QName
helpersOf group params body = Array.nub do
  c <- callsIn group (map _.name params) body
  arg <- c.args
  case spine arg of
    { head: Global _ g, args } | not (null args), not (elem g group) -> [ g ]
    _ -> []

-- | Guesses for one function, best first. None means Lean should look by itself.
measures :: Array QName -> Array Param -> Expr -> Array Measure
measures group params body
  | isStructural group params body = []
  | otherwise =
      concatMap guesses (mapWithIndex Tuple params)
        <> (if null changing then [] else [ Auto ])
        <> (if Array.length changing > 1 then [ Total changing ] else [])
      where
      calls = callsIn group (map _.name params) body
      argsAt i = mapMaybe (\c -> index c.args i) calls
      changing = mapMaybe
        (\(Tuple i p) -> if isData p.type_ && (Array.length group > 1 || any (not <<< same p.name) (argsAt i)) then Just p.name else Nothing)
        (mapWithIndex Tuple params)
      isData = case _ of
        TCon (QName home _) -> home /= "Prim"
        TApp t _ -> isData t
        _ -> false

      guesses (Tuple i p) = case p.type_ of
        TCon (QName "Prim" "Int")
          | any (steps "sub" p.name) (argsAt i) -> map (down p.name) (bounds p.name) <> [ Down p.name Nothing 0, Size p.name ]
          | any (steps "add" p.name) (argsAt i) -> map (up p.name) (bounds p.name) <> [ Size p.name ]
          | any (not <<< same p.name) (argsAt i) -> [ Size p.name ]
        TApp (TCon (QName "Prim" "Array")) _
          | any (not <<< same p.name) (argsAt i) -> [ Length p.name ]
        _ -> []

      same x = case _ of
        Local _ y -> x == y
        _ -> false

      steps op x e = case spine e of
        { head: Global _ (QName _ member), args: [ _, a, _ ] } -> member == op && same x a
        _ -> false

      down x b = Down x (Just b.bound) (if b.strict then 1 else 0)
      up x b = Up x b.bound (if b.strict then 1 else 0)

      -- What a variable is compared with on the way to a call. Strict means that the
      -- bound itself still leads to a call.
      bounds x = nubBounds (concatMap (concatMap (comparisons x) <<< _.tests) calls)
      nubBounds = Array.nubByEq (\a b -> a.strict == b.strict && sameExpr a.bound b.bound)
      comparisons x e = case spine e of
        { head: Global _ (QName _ op), args: [ _, a, b ] }
          | same x a, fixed x b -> bound b op
          | same x b, fixed x a -> bound a op
          | otherwise -> comparisons x a <> comparisons x b
        { args } -> concatMap (comparisons x) args
      bound e op
        | elem op [ "eq", "notEq" ] = [ { bound: e, strict: false } ]
        | elem op [ "lessThan", "greaterThan", "lessThanOrEq", "greaterThanOrEq" ] = [ { bound: e, strict: false }, { bound: e, strict: true } ]
        | otherwise = []
      fixed x e = all (\y -> y /= x && elem y (map _.name params)) (freeLocals e) && not (any (\g -> elem g group) (globals e))

sameExpr :: Expr -> Expr -> Boolean
sameExpr a b = case a, b of
  Local _ x, Local _ y -> x == y
  Lit _ (IntLit x), Lit _ (IntLit y) -> x == y
  _, _ -> false

-- | Every recursive call, with the variables known to be parts of a parameter there
-- | and the conditions passed on the way.
callsIn :: Array QName -> Array String -> Expr -> Array Call
callsIn group params = go { smaller: [], tests: [] }
  where
  go seen e = case spine e of
    { head: Global _ name, args } | elem name group ->
      Array.cons { args, smaller: seen.smaller, tests: seen.tests } (concatMap (go seen) args)
    { head, args } | not (null args) -> concatMap (go seen) (Array.cons head args)
    _ -> case e of
      Lit _ (ArrayLit xs) -> concatMap (go seen) xs
      Lit _ (RecordLit fields) -> concatMap (go seen <<< snd) fields
      Abs _ _ b -> go seen b
      Let _ groups b -> concatMap (concatMap (go seen <<< _.expr) <<< _.binds) groups <> go seen b
      Accessor _ _ x -> go seen x
      Update _ x fields -> go seen x <> concatMap (go seen <<< snd) fields
      Case _ scrutinees alts ->
        concatMap (go seen) scrutinees
          <> concatMap (alternative (seen { tests = seen.tests <> scrutinees <> concatMap (equalities scrutinees) alts }) scrutinees) alts
      _ -> []

  alternative seen scrutinees alt =
    let
      parts = concatMap
        ( \(Tuple s b) -> case s of
            Local _ x | elem x params || elem x seen.smaller -> inside b
            _ -> []
        )
        (Array.zip scrutinees alt.binders)
      seen' = seen { smaller = seen.smaller <> parts }
    in
      case alt.body of
        Plain b -> go seen' b
        Guarded gs ->
          let
            all' = seen' { tests = seen'.tests <> map _.guard gs }
          in
            concatMap (\g -> go seen' g.guard <> go all' g.expr) gs

  -- Matching on a number is comparing with it.
  equalities scrutinees alt = concat $ Array.zipWith
    ( \s b -> case b of
        LitBinder (IntLit n) -> [ foldl (App noPos false) (Global noPos (QName "Data.Eq" "eq")) [ s, s, Lit noPos (IntLit n) ] ]
        _ -> []
    )
    scrutinees
    alt.binders

  -- The variables strictly inside a pattern.
  inside = case _ of
    NamedBinder _ b -> inside b
    CtorBinder _ _ bs -> concatMap patternVars bs
    _ -> []
