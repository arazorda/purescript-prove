-- | Works out the types of local definitions, which the compiler doesn't record.
-- |
-- | Mistakes here can't make a false theorem pass: Lean checks every type again.
module PursProve.Infer (Inferred, infer) where

import Prelude

import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State (State, runState)
import Control.Monad.State.Class (gets, modify_)
import Data.Array (concatMap, elem, filter, length, null, zip)
import Data.Array as Array
import Data.Either (Either)
import Data.Foldable (foldM, foldl, for_)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (Pattern(..), stripPrefix)
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..), fst, snd)
import PursProve.CoreFn (Binder(..), Body(..), Expr(..), Group, Literal(..), QName(..), showQName)
import PursProve.Docs (Ty(..))
import PursProve.Env (Env, classFields, fn, foralls, globalType, rowVars, stripForalls, substType, typeSpine, typeVars, unitType)

type Inferred =
  { expr :: Expr
  , locals :: Map String Ty
  -- | Locals that were bound more than once, so the map can't be trusted on them.
  , repeated :: Set String
  -- | Uses of functions over open records. `expr` calls each by a name of its own.
  , rows :: Map QName { function :: QName, at :: Array (Tuple String Ty) }
  }

type St =
  { next :: Int
  , solved :: Map String Ty
  , locals :: Map String Ty
  , repeated :: Set String
  , rows :: Map QName { function :: QName, at :: Array (Tuple String Ty) }
  }

type I = ExceptT String (State St)

type Locals = Map String Ty

-- | Expects a normal type.
infer :: Env -> Ty -> Expr -> Either String Inferred
infer env type_ expr = result <#> \e ->
  { expr: e
  , locals: map finish final.locals
  , repeated: final.repeated
  , rows: map (\r -> r { at = map (map finish) r.at }) final.rows
  }
  where
  Tuple result final = runState (runExceptT (check env Map.empty expr (stripForalls type_).body))
    { next: 0, solved: Map.empty, locals: Map.empty, repeated: Set.empty, rows: Map.empty }
  finish = settle <<< applySolved final.solved

  -- Nothing depends on what is still unknown, so it can be anything.
  settle t = substType (Map.fromFoldable (concatMap known (typeVars t))) t
  known v
    | isRowMeta v = [ Tuple v TRowEmpty ]
    | isMeta v = [ Tuple v unitType ]
    | otherwise = []

-- Unknown types. No PureScript type variable starts with a question mark.

isMeta :: String -> Boolean
isMeta = isJust <<< stripPrefix (Pattern "?")

isRowMeta :: String -> Boolean
isRowMeta = isJust <<< stripPrefix (Pattern "?r")

number :: I Int
number = do
  n <- gets _.next
  modify_ _ { next = n + 1 }
  pure n

fresh :: I Ty
fresh = number <#> \n -> TVar ("?" <> show n)

freshRow :: I Ty
freshRow = number <#> \n -> TVar ("?r" <> show n)

applySolved :: Map String Ty -> Ty -> Ty
applySolved solved = go
  where
  go = case _ of
    TVar v | Just t <- Map.lookup v solved -> go t
    TApp f a -> TApp (go f) (go a)
    TForAll v t -> TForAll v (go t)
    TRowCons l t r -> TRowCons l (go t) (go r)
    t -> t

resolve :: Ty -> I Ty
resolve t = gets \s -> applySolved s.solved t

instantiate :: Ty -> I { type_ :: Ty, at :: Array (Tuple String Ty) }
instantiate t = do
  let { vars, body } = stripForalls t
  let rows = rowVars body
  at <- for vars \v -> Tuple v <$> if elem v rows then freshRow else fresh
  pure { type_: substType (Map.fromFoldable at) body, at: filter (\(Tuple v _) -> elem v rows) at }

-- | Treats the variables of a `forall` as types that nothing is known about.
skolemize :: Ty -> I Ty
skolemize t = do
  let { vars, body } = stripForalls t
  at <- for vars \v -> number <#> \n -> Tuple v (TVar (v <> "'" <> show n))
  pure (substType (Map.fromFoldable at) body)

unify :: Ty -> Ty -> I Unit
unify a b = do
  a' <- resolve a
  b' <- resolve b
  case a', b' of
    TVar x, TVar y | x == y -> pure unit
    TVar x, _ | isMeta x -> solve x b'
    _, TVar y | isMeta y -> solve y a'
    TCon x, TCon y | x == y -> pure unit
    TApp f x, TApp g y -> unify f g *> unify x y
    TRowEmpty, TRowEmpty -> pure unit
    TRowCons _ _ _, _ -> unifyRows a' b'
    _, TRowCons _ _ _ -> unifyRows a' b'
    TForAll _ _, TForAll _ _ -> do
      n <- number
      let
        x = stripForalls a'
        y = stripForalls b'
        names = Array.mapWithIndex (\i _ -> TVar ("'" <> show n <> "." <> show i)) x.vars
      if length x.vars /= length y.vars then mismatch a' b'
      else unify (substType (Map.fromFoldable (zip x.vars names)) x.body) (substType (Map.fromFoldable (zip y.vars names)) y.body)
    _, _ -> mismatch a' b'
  where
  solve v t
    | elem v (typeVars t) = throwError "a type that contains itself"
    | otherwise = modify_ \s -> s { solved = Map.insert v t s.solved }

mismatch :: forall a. Ty -> Ty -> I a
mismatch a b = throwError (showTy a <> " doesn't match " <> showTy b)

showTy :: Ty -> String
showTy = case _ of
  TVar v -> v
  TCon n -> showQName n
  TApp f a -> showTy f <> " (" <> showTy a <> ")"
  TForAll v t -> "forall " <> v <> ". " <> showTy t
  TConstrained _ t -> showTy t
  TRowCons l t r -> l <> " :: " <> showTy t <> " | " <> showTy r
  TRowEmpty -> "()"
  TOther t -> t

unifyRows :: Ty -> Ty -> I Unit
unifyRows a b = do
  let x = row a
  let y = row b
  for_ x.fields \(Tuple l t) -> for_ (find l y.fields) (unify t)
  let onlyX = filter (\(Tuple l _) -> not (isJust (find l y.fields))) x.fields
  let onlyY = filter (\(Tuple l _) -> not (isJust (find l x.fields))) y.fields
  case null onlyX, null onlyY of
    true, true -> unify x.tail y.tail
    false, true -> unify y.tail (build onlyX x.tail)
    true, false -> unify x.tail (build onlyY y.tail)
    false, false -> do
      rest <- freshRow
      unify x.tail (build onlyY rest)
      unify y.tail (build onlyX rest)
  where
  find l = map snd <<< Array.find (\(Tuple l' _) -> l == l')

row :: Ty -> { fields :: Array (Tuple String Ty), tail :: Ty }
row = go []
  where
  go fields = case _ of
    TRowCons l t rest -> go (Array.snoc fields (Tuple l t)) rest
    tail -> { fields, tail }

build :: Array (Tuple String Ty) -> Ty -> Ty
build fields tail = Array.foldr (\(Tuple l t) -> TRowCons l t) tail fields

record :: Ty -> Ty
record = TApp (TCon (QName "Prim" "Record"))

prim :: String -> Ty
prim name = TCon (QName "Prim" name)

array :: Ty -> Ty
array = TApp (prim "Array")

-- Expressions

type Typed = { expr :: Expr, type_ :: Ty }

declareLocal :: String -> Ty -> Locals -> I Locals
declareLocal name t locals = do
  modify_ \s -> s
    { locals = Map.insert name t s.locals
    , repeated = if Map.member name s.locals then Set.insert name s.repeated else s.repeated
    }
  pure (Map.insert name t locals)

synth :: Env -> Locals -> Expr -> I Typed
synth env locals expr = case expr of
  Local _ x -> do
    t <- maybe (throwError ("unknown variable " <> x)) pure (Map.lookup x locals)
    { expr, type_: _ } <<< _.type_ <$> instantiate t
  -- Stands in for whatever the compiler didn't bother to pass.
  Global _ (QName "Prim" "undefined") -> { expr, type_: _ } <$> fresh
  Global pos name@(QName home short) -> do
    t <- maybe (throwError ("the type of " <> showQName name <> " isn't known")) pure (globalType env name)
    { type_, at } <- instantiate t
    if null at || not (Map.member name env.groups) then pure { expr, type_ }
    else do
      n <- number
      let use = QName home (short <> "#" <> show n)
      modify_ \s -> s { rows = Map.insert use { function: name, at } s.rows }
      pure { expr: Global pos use, type_ }
  Lit pos l -> case l of
    IntLit _ -> pure { expr, type_: prim "Int" }
    NumberLit _ -> pure { expr, type_: prim "Number" }
    StringLit _ -> pure { expr, type_: prim "String" }
    CharLit _ -> pure { expr, type_: prim "Char" }
    BoolLit _ -> pure { expr, type_: prim "Boolean" }
    ArrayLit xs -> do
      t <- fresh
      xs' <- traverse (\x -> check env locals x t) xs
      pure { expr: Lit pos (ArrayLit xs'), type_: array t }
    RecordLit fields -> do
      fields' <- for fields \(Tuple label e) -> Tuple label <$> synth env locals e
      pure
        { expr: Lit pos (RecordLit (map (map _.expr) fields'))
        , type_: record (build (map (map _.type_) fields') TRowEmpty)
        }
    OtherLit what -> throwError (what <> " values aren't supported")
  App pos flag f a -> do
    f' <- synth env locals f
    t <- resolve f'.type_
    { arg, result } <- case t of
      TApp (TApp (TCon (QName "Prim" "Function")) x) y -> pure { arg: x, result: y }
      _ -> do
        x <- fresh
        y <- fresh
        unify t (fn x y)
        pure { arg: x, result: y }
    a' <- check env locals a arg
    { type_ } <- instantiate =<< resolve result
    pure { expr: App pos flag f'.expr a', type_ }
  Abs pos x body -> do
    t <- fresh
    inner <- declareLocal x t locals
    body' <- synth env inner body
    pure { expr: Abs pos x body'.expr, type_: fn t body'.type_ }
  Accessor pos label e -> do
    e' <- synth env locals e
    t <- resolve e'.type_
    let { head, args } = typeSpine t
    case head of
      TCon c | Just { params, fields } <- classFields env c, Just (Tuple _ field) <- Array.find (\(Tuple l _) -> l == label) fields -> do
        { type_ } <- instantiate (substType (Map.fromFoldable (zip params args)) field)
        pure { expr: Accessor pos label e'.expr, type_ }
      _ -> do
        field <- fresh
        rest <- freshRow
        unify t (record (TRowCons label field rest))
        { type_ } <- instantiate =<< resolve field
        pure { expr: Accessor pos label e'.expr, type_ }
  Update pos e fields -> do
    e' <- synth env locals e
    old <- for fields \(Tuple label _) -> Tuple label <$> fresh
    rest <- freshRow
    unify e'.type_ (record (build old rest))
    fields' <- for fields \(Tuple label x) -> Tuple label <$> synth env locals x
    pure
      { expr: Update pos e'.expr (map (map _.expr) fields')
      , type_: record (build (map (map _.type_) fields') rest)
      }
  Constructor _ _ name -> throwError ("unexpected constructor " <> name)
  Let _ _ _ -> unknown
  Case _ _ _ -> unknown
  where
  unknown = do
    t <- fresh
    expr' <- check env locals expr t
    pure { expr: expr', type_: t }

check :: Env -> Locals -> Expr -> Ty -> I Expr
check env locals expr expected = do
  t <- resolve expected
  case expr, t of
    _, TForAll _ _ -> check env locals expr =<< skolemize t
    Abs pos x body, TApp (TApp (TCon (QName "Prim" "Function")) a) b -> do
      inner <- declareLocal x a locals
      Abs pos x <$> check env inner body b
    Lit pos (RecordLit fields), TApp (TCon (QName "Prim" "Record")) r
      | known <- (row r).fields, Array.all (\(Tuple l _) -> elem l (map fst known)) fields, length fields == length known -> do
          unify (row r).tail TRowEmpty
          fields' <- for fields \(Tuple label e) ->
            Tuple label <$> case Array.find (\(Tuple l _) -> l == label) known of
              Just (Tuple _ t') -> check env locals e t'
              Nothing -> throwError ("unknown field " <> label)
          pure (Lit pos (RecordLit fields'))
    Let pos groups body, _ -> do
      { inner, groups' } <- foldM
        (\acc g -> group env acc.inner g <#> \g' -> { inner: g'.inner, groups': Array.snoc acc.groups' g'.group })
        { inner: locals, groups': [] }
        groups
      Let pos groups' <$> check env inner body t
    Case pos scrutinees alts, _ -> do
      scrutinees' <- traverse (synth env locals) scrutinees
      alts' <- for alts \alt -> do
        inner <- foldM (\acc (Tuple b s) -> bindPattern env acc b s.type_) locals (zip alt.binders scrutinees')
        body <- case alt.body of
          Plain e -> Plain <$> check env inner e t
          Guarded gs -> Guarded <$> for gs \g -> do
            guard <- check env inner g.guard (prim "Boolean")
            e <- check env inner g.expr t
            pure { guard, expr: e }
        pure (alt { body = body })
      pure (Case pos (map _.expr scrutinees') alts')
    _, _ -> do
      found <- synth env locals expr
      unify found.type_ t
      pure found.expr

-- | A local function that works for any type may be used at several.
group :: Env -> Locals -> Group -> I { inner :: Locals, group :: Group }
group env locals g
  | g.recursive = do
      types <- for g.binds (const fresh)
      let named = zip (map _.name g.binds) types
      inside <- pure (foldl (\m (Tuple n t) -> Map.insert n t m) locals named)
      binds <- for (zip g.binds types) \(Tuple b t) -> (\e -> b { expr = e }) <$> check env inside b.expr t
      general <- generalize locals types
      inner <- foldM (\acc (Tuple b t) -> declareLocal b.name t acc) locals (zip g.binds general)
      pure { inner, group: g { binds = binds } }
  | otherwise = do
      binds <- for g.binds \b -> do
        typed <- synth env locals b.expr
        t <- case b.expr of
          Abs _ _ _ -> generalize locals [ typed.type_ ]
          _ -> pure [ typed.type_ ]
        pure { bind: b { expr = typed.expr }, t }
      inner <- foldM (\acc b -> foldM (\acc' t -> declareLocal b.bind.name t acc') acc b.t) locals binds
      pure { inner, group: g { binds = map _.bind binds } }

generalize :: Locals -> Array Ty -> I (Array Ty)
generalize locals types = do
  inside <- traverse resolve types
  outside <- traverse resolve (Array.fromFoldable (Map.values locals))
  let
    taken = Set.fromFoldable (concatMap typeVars outside)
    free = filter (\v -> isMeta v && not (isRowMeta v) && not (Set.member v taken)) (Array.nub (concatMap typeVars inside))
  names <- for free \v -> do
    n <- number
    let name = "t'" <> show n
    modify_ \s -> s { solved = Map.insert v (TVar name) s.solved }
    pure name
  for inside \t -> resolve t <#> \t' -> foralls (filter (flip elem (typeVars t')) names) t'

bindPattern :: Env -> Locals -> Binder -> Ty -> I Locals
bindPattern env locals binder t = case binder of
  NullBinder -> pure locals
  VarBinder x -> declareLocal x t locals
  NamedBinder x b -> declareLocal x t locals >>= \inner -> bindPattern env inner b t
  LitBinder l -> case l of
    IntLit _ -> locals <$ unify t (prim "Int")
    NumberLit _ -> locals <$ unify t (prim "Number")
    StringLit _ -> locals <$ unify t (prim "String")
    CharLit _ -> locals <$ unify t (prim "Char")
    BoolLit _ -> locals <$ unify t (prim "Boolean")
    ArrayLit bs -> do
      item <- fresh
      unify t (array item)
      foldM (\acc b -> bindPattern env acc b item) locals bs
    RecordLit fields -> do
      types <- for fields \(Tuple label _) -> Tuple label <$> fresh
      rest <- freshRow
      unify t (record (build types rest))
      foldM (\acc (Tuple (Tuple _ b) (Tuple _ t')) -> bindPattern env acc b t') locals (zip fields types)
    OtherLit what -> throwError (what <> " patterns aren't supported")
  CtorBinder name _ bs -> do
    signature <- maybe (throwError ("the type of " <> showQName name <> " isn't known")) pure (globalType env name)
    { type_ } <- instantiate signature
    let { types, result } = arguments (length bs) type_
    unify result t
    foldM (\acc (Tuple b t') -> resolve t' >>= bindPattern env acc b) locals (zip bs types)
  where
  arguments n = go []
    where
    go types = case _ of
      TApp (TApp (TCon (QName "Prim" "Function")) a) b | length types < n -> go (Array.snoc types a) b
      result -> { types, result }
