-- | What the checker knows about the compiled modules, and how to handle their types.
module PursProve.Env
  ( Env
  , Loaded
  , Sig
  , classFields
  , constructorOf
  , dataDecl
  , fn
  , foralls
  , globalType
  , lookupIn
  , lookupSig
  , mkEnv
  , normalType
  , reachableModules
  , rowVars
  , splitArrows
  , stripForalls
  , substType
  , superField
  , typeGroup
  , typeSpine
  , typeVars
  , unitType
  ) where

import Prelude

import Control.Alt ((<|>))
import Data.Array (concatMap, elem, filter, length, nub, null, snoc, uncons, zip, (:))
import Data.Array as Array
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (Pattern(..), stripPrefix, stripSuffix)
import Data.Tuple (Tuple(..), snd)
import PursProve.CoreFn (Group, Module, QName(..))
import PursProve.Docs (ClassUse, DataDecl, Docs, InstanceDecl, Ty(..), instanceAt)
import PursProve.Expr (globals)

type Loaded = Map String { core :: Module, docs :: Docs }

type Env =
  { modules :: Loaded
  , groups :: Map QName Group
  -- | Class members, with their class.
  , members :: Map QName QName
  -- | Definitions the checker made itself, such as local functions it took out.
  , made :: Map QName Ty
  }

type Sig = { type_ :: Ty, instance_ :: Maybe InstanceDecl }

mkEnv :: Loaded -> Env
mkEnv modules =
  { modules
  , groups: Map.fromFoldable do
      m <- entries
      group <- m.core.groups
      item <- group.binds
      pure (Tuple (QName m.core.name item.name) group)
  , members: Map.fromFoldable do
      m <- entries
      Tuple class_ decl <- Map.toUnfoldable m.docs.classes
      member <- decl.members
      pure (Tuple (QName m.core.name member.name) (QName m.core.name class_))
  , made: Map.empty
  }
  where
  entries = Array.fromFoldable (Map.values modules)

lookupIn :: forall a. (Docs -> Map String a) -> QName -> Env -> Maybe a
lookupIn table (QName home name) env = Map.lookup home env.modules >>= \m -> Map.lookup name (table m.docs)

lookupSig :: QName -> Env -> Maybe Sig
lookupSig name env = made <|> value <|> instance_
  where
  made = { type_: _, instance_: Nothing } <$> Map.lookup name env.made
  value = { type_: _, instance_: Nothing } <<< normalType env <$> lookupIn _.values name env
  instance_ = findInstance <#> \i ->
    let
      -- Instances don't say `forall`.
      t = Array.foldr TConstrained i.head i.deps
    in
      { type_: normalType env (foralls (typeVars t) t), instance_: Just i }
  findInstance = lookupIn _.instances name env <|> do
    { binds } <- Map.lookup name env.groups
    let QName home short = name
    bound <- Array.find (\b -> b.name == short) binds
    lookupIn _.instances (QName home (instanceAt bound.pos)) env

dataDecl :: Env -> QName -> Maybe DataDecl
dataDecl env name = lookupIn _.datas name env

-- | The type a constructor belongs to. A newtype is the same as what it holds,
-- | unless it holds itself.
constructorOf :: Env -> QName -> Maybe { name :: QName, decl :: DataDecl, transparent :: Boolean }
constructorOf env (QName home ctor) = do
  m <- Map.lookup home env.modules
  Tuple short decl <- Array.find (\(Tuple _ d) -> Array.any (\c -> c.name == ctor) d.ctors) (Map.toUnfoldable m.docs.datas)
  let name = QName home short
  pure { name, decl, transparent: decl.newtype_ && null (typeGroup env name) }

-- | The types that are defined in terms of each other with this one, or none if it
-- | doesn't refer to itself.
typeGroup :: Env -> QName -> Array QName
typeGroup env name = filter (\n -> Set.member name (reach n)) (Array.fromFoldable (reach name))
  where
  reach from = go Set.empty (needs from)
  go seen todo = case uncons todo of
    Nothing -> seen
    Just { head, tail }
      | Set.member head seen -> go seen tail
      | otherwise -> go (Set.insert head seen) (needs head <> tail)
  needs n = maybe [] (concatMap (concatMap (typeNames <<< normalType env) <<< _.args) <<< _.ctors) (dataDecl env n)

typeNames :: Ty -> Array QName
typeNames = nub <<< go
  where
  go = case _ of
    TCon n -> [ n ]
    TApp f a -> go f <> go a
    TForAll _ t -> go t
    TConstrained c t -> c.class_ : concatMap go c.args <> go t
    TRowCons _ t r -> go t <> go r
    _ -> []

-- | A class's dictionary, field by field: its superclasses, then its members.
classFields :: Env -> QName -> Maybe { params :: Array String, fields :: Array (Tuple String Ty) }
classFields env name = lookupIn _.classes name env <#> \decl ->
  { params: decl.params
  , fields: Array.mapWithIndex (\i s -> Tuple (superField i s) (fn unitType (dictionary s))) decl.supers
      <> map (\m -> Tuple m.name (normalType env m.type_)) decl.members
  }

superField :: Int -> ClassUse -> String
superField i { class_: QName _ name } = name <> show i

-- Types

unitType :: Ty
unitType = TCon (QName "Data.Unit" "Unit")

fn :: Ty -> Ty -> Ty
fn a b = TApp (TApp (TCon (QName "Prim" "Function")) a) b

dictionary :: ClassUse -> Ty
dictionary c = foldl TApp (TCon c.class_) c.args

foralls :: Array String -> Ty -> Ty
foralls vars t = Array.foldr TForAll t vars

stripForalls :: Ty -> { vars :: Array String, body :: Ty }
stripForalls = go []
  where
  go vars = case _ of
    TForAll v t -> go (snoc vars v) t
    body -> { vars, body }

splitArrows :: Ty -> { vars :: Array String, args :: Array Ty, result :: Ty }
splitArrows t = go [] outer.body
  where
  outer = stripForalls t
  go args = case _ of
    TApp (TApp (TCon (QName "Prim" "Function")) a) b -> go (snoc args a) b
    result -> { vars: outer.vars, args, result }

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
          taken = concatMap typeVars (Array.fromFoldable (Map.values inner))
          v' = unused taken v
        in
          TForAll v' (substType (if v' == v then inner else Map.insert v (TVar v') inner) t)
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
rowVars = nub <<< go
  where
  go = case _ of
    TApp (TCon (QName "Prim" "Record")) row -> tail row
    TApp f a -> go f <> go a
    TForAll v t -> filter (_ /= v) (go t)
    TRowCons l t r -> tail (TRowCons l t r)
    _ -> []
  tail = case _ of
    TRowCons _ t r -> go t <> tail r
    TVar v -> [ v ]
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
        | otherwise -> foldl TApp (TCon name) (map go args)
      { head, args: [] } -> head
      { head, args } -> foldl TApp (go head) (map go args)

  arrow a b = case b of
    TForAll v inner ->
      let
        v' = unused (typeVars a) v
      in
        TForAll v' (arrow a (if v' == v then inner else substType (Map.singleton v (TVar v')) inner))
    _ -> fn a b

  expand name args = operator <|> synonym <|> uncurried name args
    where
    operator = (\target -> foldl TApp (TCon target) args) <$> lookupIn _.operators name env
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
    Array.foldr fn (result last) (if null init then [ unitType ] else init)

-- | The type of anything a module can refer to.
globalType :: Env -> QName -> Maybe Ty
globalType env name@(QName home short) = case home, short of
  "Prim", "undefined" -> Just unitType
  _, _ -> (_.type_ <$> lookupSig name env) <|> member <|> dict <|> ctor
  where
  member = do
    class_ <- Map.lookup name env.members
    { params, fields } <- classFields env class_
    Tuple _ t <- Array.find (\(Tuple l _) -> l == short) fields
    pure (normalType env (foralls params (fn (applyTo class_ params) t)))
  dict = do
    class_ <- QName home <$> stripSuffix (Pattern "$Dict") short
    { params, fields } <- classFields env class_
    let record = TApp (TCon (QName "Prim" "Record")) (Array.foldr (\(Tuple l t) -> TRowCons l t) TRowEmpty fields)
    pure (foralls params (fn record (applyTo class_ params)))
  ctor = do
    c <- constructorOf env name
    { args } <- Array.find (\x -> x.name == short) c.decl.ctors
    pure (normalType env (foralls c.decl.params (Array.foldr fn (applyTo c.name c.decl.params) args)))
  applyTo n params = foldl TApp (TCon n) (map TVar params)

-- | The modules that hold the code and the types these definitions depend on.
reachableModules :: Env -> Array QName -> Set String
reachableModules env = go Set.empty <<< map Value
  where
  go seen todo = case uncons todo of
    Nothing -> Set.map home seen
    Just { head, tail }
      | Set.member head seen -> go seen tail
      | otherwise -> go (Set.insert head seen) (next head <> tail)

  home = case _ of
    Value (QName m _) -> m
    Type_ (QName m _) -> m

  next = case _ of
    Value name ->
      -- Definitions that depend on each other are translated together.
      concatMap (map Value <<< globals <<< _.expr) (maybe [] _.binds (Map.lookup name env.groups))
        <> typesOf (globalType env name)
        <> map Type_ (Array.fromFoldable (Map.lookup name env.members))
    Type_ name ->
      concatMap (typesOf <<< Just) (maybe [] (concatMap _.args <<< _.ctors) (dataDecl env name))
        <> concatMap (typesOf <<< Just) (maybe [] (map snd <<< _.fields) (classFields env name))
        <> typesOf (_.body <$> lookupIn _.synonyms name env)

  typesOf = maybe [] (map Type_ <<< typeNames)

data Reached = Value QName | Type_ QName

derive instance Eq Reached
derive instance Ord Reached
