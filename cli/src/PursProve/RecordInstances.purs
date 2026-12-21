-- | `==`, `compare` and `show` on records.
-- |
-- | Prelude builds these from the list of labels in a type, and looks fields up by
-- | name. That has no type in Lean, so each set of labels gets an ordinary instance
-- | that does the same.
module PursProve.RecordInstances (made, named) where

import Prelude

import Data.Array (foldr, mapWithIndex, uncons, zip, (:))
import Data.Array as Array
import Data.Maybe (Maybe(..))
import Data.String (Pattern(..), joinWith, split, stripPrefix, stripSuffix)
import Data.String as String
import Data.Tuple (Tuple(..))
import PursProve.CoreFn (Binder(..), Body(..), Expr(..), Literal(..), QName(..), exprPos, noPos)
import PursProve.Docs (Ty(..))
import PursProve.Env (fn, foralls)
import PursProve.Expr (applyTo, rewrite, spine)

-- | Uses the ordinary instances in place of Prelude's.
named :: Expr -> Expr
named = rewrite \e -> case spine e of
  { head: Global _ (QName "Data.Eq" "eqRec"), args: [ _, list ] } -> use e "Data.Eq" "eq" <$> fields list
  { head: Global _ (QName "Data.Ord" "ordRecord"), args: [ _, list ] } -> use e "Data.Ord" "ord" <$> fields list
  { head: Global _ (QName "Data.Show" "showRecord"), args: [ _, _, list ] } -> use e "Data.Show" "show" <$> fields list
  _ -> Nothing
  where
  use e home prefix fs = applyTo (exprPos e) (Global (exprPos e) (QName home (prefix <> "Record{" <> joinWith ", " (map _.label fs) <> "}"))) (map _.dict fs)

fields :: Expr -> Maybe (Array { label :: String, dict :: Expr })
fields e = case spine e of
  { head: Global _ (QName _ "eqRowNil") } -> Just []
  { head: Global _ (QName _ "ordRecordNil") } -> Just []
  { head: Global _ (QName _ "showRecordFieldsNil") } -> Just []
  { head: Global _ (QName "Data.Eq" "eqRowCons"), args: [ tail, _, label, dict ] } -> field label dict tail
  { head: Global _ (QName "Data.Ord" "ordRecordCons"), args: [ tail, _, label, dict ] } -> field label dict tail
  { head: Global _ (QName "Data.Show" "showRecordFieldsCons"), args: [ label, tail, dict ] } -> field label dict tail
  { head: Global _ (QName "Data.Show" "showRecordFieldsConsNil"), args: [ label, dict ] } -> (\l -> [ { label: l, dict } ]) <$> symbol label
  _ -> Nothing
  where
  field label dict tail = (\l fs -> { label: l, dict } : fs) <$> symbol label <*> fields tail
  symbol s = case spine s of
    { args: [ Lit _ (RecordLit [ Tuple "reflectSymbol" (Abs _ _ (Lit _ (StringLit l))) ]) ] }
      | not (String.contains (Pattern ",") l || String.contains (Pattern "}") l) -> Just l
    _ -> Nothing

-- | The definition behind a name that `named` makes.
made :: QName -> Maybe { type_ :: Ty, expr :: Expr }
made (QName home name) = case home of
  "Data.Eq" -> labels "eq" <#> \ls -> instance_ ls "Eq" [ Tuple "eq" (\_ -> eq ls) ]
  "Data.Ord" -> labels "ord" <#> \ls -> instance_ ls "Ord"
    [ Tuple "compare" (\_ -> compare ls)
    , Tuple "Eq0" (\_ -> Abs noPos "$__unused" (applyTo noPos (global "Data.Eq" ("eqRecord{" <> joinWith ", " ls <> "}")) (mapWithIndex (\i _ -> call (Accessor noPos "Eq0" (dict i)) [ global "Prim" "undefined" ]) ls)))
    ]
  "Data.Show" -> labels "show" <#> \ls -> instance_ ls "Show" [ Tuple "show" (\_ -> shown ls) ]
  _ -> Nothing
  where
  labels prefix = stripPrefix (Pattern (prefix <> "Record{")) name >>= stripSuffix (Pattern "}") <#> \inner ->
    if inner == "" then [] else split (Pattern ", ") inner
  instance_ ls class_ members =
    let
      vars = mapWithIndex (\i _ -> "t" <> show i) ls
      of_ = TApp (TCon (QName home class_))
      record = TApp (TCon (QName "Prim" "Record")) (foldr (\(Tuple l v) rest -> TRowCons l (TVar v) rest) TRowEmpty (zip ls vars))
      body = App noPos false (global home (class_ <> "$Dict")) (Lit noPos (RecordLit (map (map (_ $ unit)) members)))
    in
      { type_: foralls vars (foldr (fn <<< of_ <<< TVar) (of_ record) vars)
      , expr: foldr (\i e -> Abs noPos ("dict" <> show i) e) body (mapWithIndex const ls)
      }
  global h n = Global noPos (QName h n)
  call = applyTo noPos
  local = Local noPos
  dict i = local ("dict" <> show i)
  get l x = Accessor noPos l (local x)
  two e = Abs noPos "x" (Abs noPos "y" e)
  text = Lit noPos <<< StringLit
  eq ls = two $ joined (\a b -> call (global "Data.HeytingAlgebra" "conj") [ global "Data.HeytingAlgebra" "heytingAlgebraBoolean", a, b ]) (Lit noPos (BoolLit true))
    (mapWithIndex (\i l -> call (global "Data.Eq" "eq") [ dict i, get l "x", get l "y" ]) ls)
  compare ls = two $ joined
    ( \a b -> Case noPos [ a ]
        [ { binders: [ CtorBinder (QName "Data.Ordering" "EQ") "Ordering" [] ], body: Plain b }
        , { binders: [ VarBinder "other" ], body: Plain (local "other") }
        ]
    )
    (global "Data.Ordering" "EQ")
    (mapWithIndex (\i l -> call (global "Data.Ord" "compare") [ dict i, get l "x", get l "y" ]) ls)
  shown ls = Abs noPos "x" $ append (text "{") $ append (body ls) (text "}")
    where
    append a b = call (global "Data.Semigroup" "append") [ global "Data.Semigroup" "semigroupString", a, b ]
    body = case _ of
      [] -> text ""
      _ -> append (joined (\a b -> append a (append (text ",") b)) (text "") (mapWithIndex (\i l -> append (text (" " <> l <> ": ")) (call (global "Data.Show" "show") [ dict i, get l "x" ])) ls)) (text " ")
  joined f none es = case uncons (Array.reverse es) of
    Nothing -> none
    Just { head, tail } -> Array.foldl (flip f) head tail
