-- | What the checker knows about the compiled modules, and how to handle their types.
module PursProve.Env where

import Prelude

import Control.Alt ((<|>))
import Data.Array (concatMap, elem, filter, find, foldl, foldr, length, mapWithIndex, nub, null, snoc, zip, (:))
import Data.Array as Array
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (Pattern(..), stripPrefix, stripSuffix)
import Data.Tuple (Tuple(..))
import PursProve.CoreFn (Group, Module, QName(..))
import PursProve.Docs (ClassUse, DataDecl, Docs, InstanceDecl, InstanceName(..), Ty(..))

type Loaded = Map String { core :: Module, docs :: Docs }

type Env =
  { modules :: Loaded
  -- | What `lean/Models.lean` defines.
  , models :: Set String
  , groups :: Map QName Group
  -- | Class members, with their class.
  , members :: Map QName QName
  -- | The types of definitions the checker made itself, such as local functions it took out.
  , made :: Map QName Ty
  }

mkEnv :: Set String -> Loaded -> Env
mkEnv models modules =
  { modules
  , models
  , groups: Map.fromFoldable do
      m <- entries
      group <- m.core.groups
      item <- group.binds
      pure (Tuple (QName m.core.name item.name) group)
  , members: Map.fromFoldable do
      m <- entries
      Tuple class_ decl <- Map.toUnfoldable m.docs.classes
      Tuple name _ <- decl.members
      pure (Tuple (QName m.core.name name) (QName m.core.name class_))
  , made: Map.empty
  }
  where
  entries = Array.fromFoldable (Map.values modules)

lookupIn :: forall a. (Docs -> Map String a) -> QName -> Env -> Maybe a
lookupIn table (QName home name) env = Map.lookup home env.modules >>= \m -> Map.lookup name (table m.docs)

isModel :: QName -> Env -> Boolean
isModel (QName home name) env = Set.member (home <> "." <> name) env.models

-- | The type of a definition.
typeOf :: QName -> Env -> Maybe Ty
typeOf name env = Map.lookup name env.made
  <|> (normalType env <$> lookupIn _.values name env)
  <|> (instanceType <$> instanceDecl name env)
  where
  -- Instances don't say `forall`.
  instanceType i = let t = foldr TConstrained i.head i.deps in normalType env (foralls (typeVars t) t)

instanceDecl :: QName -> Env -> Maybe InstanceDecl
instanceDecl name@(QName home short) env = do
  { docs } <- Map.lookup home env.modules
  Map.lookup (Title short) docs.instances <|> do
    { binds } <- Map.lookup name env.groups
    { pos } <- find (\b -> b.name == short) binds
    Map.lookup (At pos.line pos.column) docs.instances

dataDecl :: Env -> QName -> Maybe DataDecl
dataDecl env name = lookupIn _.datas name env

-- | A newtype is the same as what it holds, unless it holds itself.
isTransparent :: Env -> QName -> Boolean
isTransparent env name = maybe false _.newtype_ (dataDecl env name) && not (Set.member name (reach name))
  where
  reach n = closure (typesInside env) (typesInside env n)

-- | The types that are defined in terms of each other with this one, and itself.
typeGroup :: Env -> QName -> Array QName
typeGroup env name = Array.fromFoldable (Set.filter (\n -> n == name || Set.member name (reach n)) (Set.insert name (reach name)))
  where
  reach n = closure (typesInside env) (typesInside env n)

typesInside :: Env -> QName -> Set QName
typesInside env name = Set.fromFoldable (concatMap (concatMap (typeNames <<< normalType env) <<< _.args) (maybe [] _.ctors (dataDecl env name)))

-- | Everything these lead to, and themselves.
closure :: forall a. Ord a => (a -> Set a) -> Set a -> Set a
closure next = go Set.empty
  where
  go seen new
    | Set.isEmpty new = seen
    | otherwise = let seen' = Set.union seen new in go seen' (Set.difference (Set.unions (map next (Array.fromFoldable new))) seen')

typeNames :: Ty -> Array QName
typeNames = case _ of
  TCon n -> [ n ]
  TApp f a -> typeNames f <> typeNames a
  TForAll _ t -> typeNames t
  TRowCons _ t r -> typeNames t <> typeNames r
  _ -> []

-- | A class's dictionary, field by field: its superclasses, then its members.
classFields :: Env -> QName -> Maybe { params :: Array String, kind :: Maybe Ty, fields :: Array (Tuple String Ty) }
classFields env name = lookupIn _.classes name env <#> \decl ->
  { params: decl.params
  , kind: decl.kind
  , fields: mapWithIndex (\i s@{ class_: QName _ short } -> Tuple (short <> show i) (normalType env (fn unitType (dictionary s)))) decl.supers
      <> map (map (normalType env)) decl.members
  }

-- Types

unitType :: Ty
unitType = TCon (QName "Data.Unit" "Unit")

prim :: String -> Ty
prim = TCon <<< QName "Prim"

fn :: Ty -> Ty -> Ty
fn a b = TApp (TApp (prim "Function") a) b

applyType :: QName -> Array Ty -> Ty
applyType name = foldl TApp (TCon name)

record :: Array (Tuple String Ty) -> Ty -> Ty
record fields rest = TApp (prim "Record") (foldr (\(Tuple l t) -> TRowCons l t) rest fields)

dictionary :: ClassUse -> Ty
dictionary c = applyType c.class_ c.args

foralls :: Array String -> Ty -> Ty
foralls vars t = foldr TForAll t vars

splitForalls :: Ty -> { vars :: Array String, body :: Ty }
splitForalls = go []
  where
  go vars = case _ of
    TForAll v t -> go (snoc vars v) t
    body -> { vars, body }

splitArrows :: Ty -> { args :: Array Ty, result :: Ty }
splitArrows = go []
  where
  go args = case _ of
    TApp (TApp (TCon (QName "Prim" "Function")) a) b -> go (snoc args a) b
    result -> { args, result }

typeSpine :: Ty -> { head :: Ty, args :: Array Ty }
typeSpine = go []
  where
  go args = case _ of
    TApp f a -> go (a : args) f
    head -> { head, args }

substType :: Map String Ty -> Ty -> Ty
substType env
  | Map.isEmpty env = identity
  | otherwise = case _ of
      TVar v -> fromMaybe (TVar v) (Map.lookup v env)
      TApp f a -> TApp (substType env f) (substType env a)
      TForAll v t ->
        let
          inner = Map.delete v env
          v' = unused (concatMap typeVars (Array.fromFoldable (Map.values inner))) v
        in
          TForAll v' (substType (Map.insert v (TVar v') inner) t)
      TConstrained c t -> TConstrained c { args = map (substType env) c.args } (substType env t)
      TRowCons l t r -> TRowCons l (substType env t) (substType env r)
      t -> t

unused :: Array String -> String -> String
unused taken v = if elem v taken then unused taken (v <> "'") else v

typeVars :: Ty -> Array String
typeVars = nub <<< case _ of
  TVar v -> [ v ]
  TApp f a -> typeVars f <> typeVars a
  TForAll v t -> filter (_ /= v) (typeVars t)
  TConstrained c t -> concatMap typeVars c.args <> typeVars t
  TRowCons _ t r -> typeVars t <> typeVars r
  _ -> []

-- | The variables that stand for the rest of a record. Expects a normal type.
rowVars :: Ty -> Array String
rowVars = nub <<< case _ of
  TApp (TCon (QName "Prim" "Record")) (TVar v) -> [ v ]
  TApp f a -> rowVars f <> rowVars a
  TForAll v t -> filter (_ /= v) (rowVars t)
  TRowCons _ t (TVar v) -> snoc (rowVars t) v
  TRowCons _ t r -> rowVars t <> rowVars r
  _ -> []

-- | One way to write each type: no synonyms, constraints as arguments, and every
-- | `forall` as far left as it goes.
normalType :: Env -> Ty -> Ty
normalType env = go
  where
  go t = case t of
    TForAll v b -> TForAll v (go b)
    TConstrained c b -> arrow (go (dictionary c)) (go b)
    TRowCons l a r -> TRowCons l (go a) (go r)
    _ -> case typeSpine t of
      { head: TCon (QName "Prim" "Function"), args: [ a, b ] } -> arrow (go a) (go b)
      { head: TCon name, args }
        | Just expanded <- expand name args -> go expanded
        | otherwise -> applyType name (map go args)
      { head, args: [] } -> head
      { head, args } -> foldl TApp (go head) (map go args)

  arrow a b = case b of
    TForAll v inner -> let v' = unused (typeVars a) v in TForAll v' (arrow a (substType (Map.singleton v (TVar v')) inner))
    _ -> fn a b

  expand name args = operator <|> synonym <|> uncurried name args
    where
    operator = (\target -> applyType target args) <$> lookupIn _.operators name env
    synonym = do
      s <- lookupIn _.synonyms name env
      let n = length s.params
      if length args < n then Nothing
      else Just (foldl TApp (substType (Map.fromFoldable (zip s.params args)) s.body) (Array.drop n args))

  -- `Fn2 a b c` and the like are functions that JavaScript calls with all arguments at once.
  uncurried (QName home name) args = case home of
    "Data.Function.Uncurried" | isJust (stripPrefix (Pattern "Fn") name) -> curried identity args
    "Effect.Uncurried" | isJust (stripPrefix (Pattern "EffectFn") name) -> curried (TApp (TCon (QName "Effect" "Effect"))) args
    _ -> Nothing
  curried result args = Array.unsnoc args <#> \{ init, last } ->
    foldr fn (result last) (if null init then [ unitType ] else init)

-- | The type of anything a module can refer to.
globalType :: Env -> QName -> Maybe Ty
globalType env name@(QName home short) = typeOf name env <|> member <|> dict <|> ctor
  where
  member = do
    class_ <- Map.lookup name env.members
    { params, fields } <- classFields env class_
    Tuple _ t <- find (\(Tuple l _) -> l == short) fields
    pure (normalType env (foralls params (fn (applied class_ params) t)))
  dict = do
    class_ <- QName home <$> stripSuffix (Pattern "$Dict") short
    { params, fields } <- classFields env class_
    pure (foralls params (fn (record fields TRowEmpty) (applied class_ params)))
  ctor = do
    type_ <- constructed name env
    { params, ctors } <- dataDecl env type_
    { args } <- find (\c -> c.name == short) ctors
    pure (normalType env (foralls params (foldr fn (applied type_ params) args)))
  applied n params = applyType n (map TVar params)

-- | The type a constructor belongs to.
constructed :: QName -> Env -> Maybe QName
constructed (QName home ctor) env = do
  { docs } <- Map.lookup home env.modules
  Tuple name _ <- find (\(Tuple _ d) -> elem ctor (map _.name d.ctors)) (Map.toUnfoldable docs.datas :: Array _)
  pure (QName home name)
