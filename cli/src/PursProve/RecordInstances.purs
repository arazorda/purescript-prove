-- | `==`, `compare` and `show` on records.
-- |
-- | Prelude builds these from the list of labels in a type, and looks fields up by
-- | name. That has no type in Lean, so each set of labels gets an ordinary instance
-- | that does the same.
module PursProve.RecordInstances (made, named) where

import Prelude

import Data.Argonaut.Core (stringify)
import Data.Argonaut.Decode (decodeJson)
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (elem, foldr, mapWithIndex, zip, zipWith, (:))
import Data.Array as Array
import Data.Either (hush)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String (Pattern(..), stripPrefix)
import Data.Tuple (Tuple(..))
import PursProve.CoreFn (Binder(..), Expr(..), Literal(..), QName(..), abstract, apply', global, spine)
import PursProve.Docs (Ty(..))
import PursProve.Env (applyType, fn, foralls, record)

-- | Uses the ordinary instance in place of Prelude's.
named :: Expr -> Expr
named e = fromMaybe e case spine e of
  { head: Global _ (QName "Data.Eq" "eqRec"), args: [ _, list ] } -> use "Data.Eq" <$> fields list
  { head: Global _ (QName "Data.Ord" "ordRecord"), args: [ _, list ] } -> use "Data.Ord" <$> fields list
  { head: Global _ (QName "Data.Show" "showRecord"), args: [ _, _, list ] } -> use "Data.Show" <$> fields list
  _ -> Nothing
  where
  use home fs = apply' (instanceFor home (map _.label fs)) (map _.dict fs)

instanceFor :: String -> Array String -> Expr
instanceFor home labels = global home ("record" <> stringify (encodeJson labels))

fields :: Expr -> Maybe (Array { label :: String, dict :: Expr })
fields e = case spine e of
  { head: Global _ (QName _ name) } | elem name [ "eqRowNil", "ordRecordNil", "showRecordFieldsNil" ] -> Just []
  { head: Global _ (QName _ name), args: [ rest, _, label, dict ] } | name == "eqRowCons" || name == "ordRecordCons" -> field label dict (fields rest)
  { head: Global _ (QName _ "showRecordFieldsCons"), args: [ label, rest, dict ] } -> field label dict (fields rest)
  { head: Global _ (QName _ "showRecordFieldsConsNil"), args: [ label, dict ] } -> field label dict (Just [])
  _ -> Nothing
  where
  field label dict rest = case spine label of
    { args: [ Lit (RecordLit [ Tuple _ (Abs _ (Lit (StringLit l))) ]) ] } -> ({ label: l, dict } : _) <$> rest
    _ -> Nothing

-- | The definition behind a name that `named` makes.
made :: QName -> Maybe { type_ :: Ty, expr :: Expr }
made (QName home name) = do
  raw <- stripPrefix (Pattern "record") name
  labels :: Array String <- hush (decodeJson =<< parseJson raw)
  case home of
    "Data.Eq" -> Just (instance_ labels "Eq" [ Tuple "eq" (equal labels) ])
    "Data.Ord" -> Just (instance_ labels "Ord" [ Tuple "compare" (compared labels), Tuple "Eq0" (Abs "_" (apply' (instanceFor "Data.Eq" labels) (mapWithIndex (\i _ -> superclass i) labels))) ])
    "Data.Show" -> Just (instance_ labels "Show" [ Tuple "show" (shown labels) ])
    _ -> Nothing
  where
  instance_ labels class_ members =
    let
      vars = mapWithIndex (\i _ -> "t" <> show i) labels
      type_ t = applyType (QName home class_) [ t ]
    in
      { type_: foralls vars (foldr (fn <<< type_ <<< TVar) (type_ (record (zipWith (\l v -> Tuple l (TVar v)) labels vars) TRowEmpty)) vars)
      , expr: abstract (mapWithIndex (\i _ -> "dict" <> show i) labels) (App (global home (class_ <> "$Dict")) (Lit (RecordLit members)))
      }
  dict i = Local ("dict" <> show i)
  superclass i = App (Accessor "Eq0" (dict i)) (global "Prim" "undefined")
  -- A member of each field's instance.
  each member vars = mapWithIndex \i l -> apply' (global home member) (dict i : map (Accessor l <<< Local) vars)
  text = Lit <<< StringLit
  joined f none es = fromMaybe none (Array.unsnoc es <#> \{ init, last } -> foldr f last init)

  equal labels = abstract [ "x", "y" ] (joined both (Lit (BoolLit true)) (each "eq" [ "x", "y" ] labels))
  both a b = apply' (global "Data.HeytingAlgebra" "conj") [ global "Data.HeytingAlgebra" "heytingAlgebraBoolean", a, b ]
  compared labels = abstract [ "x", "y" ] (joined first (global "Data.Ordering" "EQ") (each "compare" [ "x", "y" ] labels))
  first a b = Case [ a ]
    [ { binders: [ CtorBinder (QName "Data.Ordering" "EQ") (QName "Data.Ordering" "Ordering") [] ], bodies: [ { guard: Nothing, expr: b } ] }
    , { binders: [ VarBinder "other" ], bodies: [ { guard: Nothing, expr: Local "other" } ] }
    ]
  shown labels = Abs "x" (foldr append (text (if labels == [] then "}" else " }")) (text "{" : Array.concat (mapWithIndex shownField (zip labels (each "show" [ "x" ] labels)))))
  shownField i (Tuple label value) = [ text ((if i == 0 then " " else ", ") <> label <> ": "), value ]
  append a b = apply' (global "Data.Semigroup" "append") [ global "Data.Semigroup" "semigroupString", a, b ]
