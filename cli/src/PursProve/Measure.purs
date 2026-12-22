-- | Finds what shrinks when a function calls itself. Lean sees that by itself when
-- | it is part of a data type, but not when an `Int` counts down or up, or when an
-- | array gets shorter.
-- |
-- | These are only guesses. Lean checks that each one really shrinks.
module PursProve.Measure (Measure(..), Param, isStructural, measures) where

import Prelude

import Data.Array (all, any, concatMap, elem, filter, fromFoldable, index, length, mapMaybe, mapWithIndex, nubEq, null, zip, (:))
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import PursProve.CoreFn (Binder(..), Expr(..), Literal(..), QName(..), everything, freeLocals, globals, parts, patternVars, spine)
import PursProve.Docs (Ty(..))
import PursProve.Env (closure)

type Param = { name :: String, type_ :: Ty }

data Measure
  -- | How far the second is above the first, plus a constant. It counts round the whole
  -- | range of `Int`, as the subtraction itself does.
  = Distance Expr Expr Int
  -- | The number itself, when it is positive.
  | Size String
  | Length String
  -- | How big these pieces of data are together.
  | Total (Array String)
  -- | What Lean finds.
  | Auto

derive instance Eq Measure

-- | Whether every call is on a part of an argument, which Lean sees by itself.
isStructural :: Array QName -> Array Param -> Expr -> Boolean
isStructural group params body =
  if length group > 1 then all (any isPart) calls
  else null calls || any (\i -> all (\args -> maybe false isPart (index args i)) calls) (mapWithIndex const params)
  where
  calls = callsIn group body
  inside = partsOf (Set.fromFoldable (map _.name params)) body
  isPart = case _ of
    Local x -> Set.member x inside
    _ -> false

-- | The arguments of every recursive call.
callsIn :: Array QName -> Expr -> Array (Array Expr)
callsIn group e = case spine e of
  { head: Global _ name, args } | elem name group -> args : concatMap (callsIn group) args
  _ -> concatMap (callsIn group) (parts e)

-- | The variables that hold a part of one of these.
partsOf :: Set String -> Expr -> Set String
partsOf vars body = closure next (Set.unions (map next (fromFoldable vars)))
  where
  next x = Set.fromFoldable
    ( everything body # concatMap case _ of
        Case scrutinees alts -> concatMap (\alt -> concatMap (within x) (zip scrutinees alt.binders)) alts
        _ -> []
    )
  within x (Tuple scrutinee binder) = if scrutinee == Local x then inner binder else []
  inner = case _ of
    NamedBinder _ b -> inner b
    CtorBinder _ _ bs -> concatMap patternVars bs
    _ -> []

-- | Guesses for one function, best first.
measures :: Array QName -> Array Param -> Expr -> Array Measure
measures group params body = nubEq (concatMap guesses changing) <> [ Auto ] <> (if length datas > 1 then [ Total datas ] else [])
  where
  calls = callsIn group body
  changing = mapMaybe (\(Tuple i p) -> { p, given: _ } <$> given (mapMaybe (_ `index` i) calls) p) (mapWithIndex Tuple params)
  given args p = if length group == 1 && all (_ == Local p.name) args then Nothing else Just args
  datas = map _.p.name (filter (isData <<< _.p.type_) changing)
  isData = case _ of
    TCon (QName home _) -> home /= "Prim"
    TApp t _ -> isData t
    _ -> false

  guesses { p: { name, type_ }, given: args } = case type_ of
    TCon (QName "Prim" "Int") -> (if any (steps "sub") args then distances (flip Distance) [ "lessThan", "greaterThanOrEq" ] else []) <> (if any (steps "add") args then distances Distance [ "greaterThan", "lessThanOrEq" ] else []) <> [ Size name ]
    TApp (TCon (QName "Prim" "Array")) _ -> [ Length name ]
    _ -> []
    where
    steps op e = case spine e of
      { head: Global _ (QName _ member), args: [ _, a, _ ] } -> member == op && a == Local name
      _ -> false
    -- `past` are the comparisons that let it take one more step from the bound itself.
    distances f past = map (\{ op, bound } -> f (Local name) bound (if elem op past then 1 else 0)) (concatMap bounds (everything body))
      <> [ f (Local name) (Lit (IntLit "0")) 0 ]
    -- What the variable is compared with, and how when it is on the left.
    bounds e = case spine e of
      { head: Global _ (QName home op), args: [ _, a, b ] } | home == "Data.Eq" || home == "Data.Ord" ->
        if a == Local name && isFixed b then [ { op, bound: b } ]
        else if b == Local name && isFixed a then [ { op: turned op, bound: a } ]
        else []
      _ -> []
    turned = case _ of
      "lessThan" -> "greaterThan"
      "greaterThan" -> "lessThan"
      "lessThanOrEq" -> "greaterThanOrEq"
      "greaterThanOrEq" -> "lessThanOrEq"
      op -> op
    isFixed e = all (\y -> y /= name && any (\p -> p.name == y) params) (freeLocals e) && not (any (_ `elem` group) (globals e))
