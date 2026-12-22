-- | Works out the types of local definitions, which the compiler doesn't record.
-- |
-- | Mistakes here can't make a false theorem pass: Lean checks every type again.
module PursProve.Infer (Inferred, RowUse, infer) where

import Prelude

import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State (State, runState)
import Control.Monad.State.Class (gets, modify_)
import Data.Array (concatMap, elem, filter, find, foldl, foldr, null, zip, (\\))
import Data.Array as Array
import Data.Either (Either)
import Data.Foldable (foldM)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust, isNothing, maybe)
import Data.String (Pattern(..), stripPrefix)
import Data.Traversable (for, for_, traverse)
import Data.Tuple (Tuple(..), snd)
import PursProve.CoreFn (Binder(..), Expr(..), Group, Literal(..), QName(..), freshenLocals, showQName)
import PursProve.Docs (Ty(..))
import PursProve.Env (Env, classFields, fn, foralls, globalType, prim, record, rowVars, splitArrows, splitForalls, substType, typeSpine, typeVars, unitType)

-- | A use of a function over open records, and what the rest of each record is there.
type RowUse = { function :: QName, at :: Array (Tuple String Ty) }

type Inferred =
  { expr :: Expr
  , locals :: Map String Ty
  -- | `expr` calls each use by a name of its own.
  , rows :: Map QName RowUse
  }

type St = { next :: Int, solved :: Map String Ty, locals :: Map String Ty, rows :: Map QName RowUse }

type I = ExceptT String (State St)

type Locals = Map String Ty

-- | Expects a normal type.
infer :: Env -> Ty -> Expr -> Either String Inferred
infer env type_ expr = result <#> \e ->
  { expr: e, locals: map finish final.locals, rows: map (\r -> r { at = map (map finish) r.at }) final.rows }
  where
  Tuple result final = runState (runExceptT (check env Map.empty (freshenLocals expr) (splitForalls type_).body))
    { next: 0, solved: Map.empty, locals: Map.empty, rows: Map.empty }
  finish = settle <<< applySolved final.solved

  -- Nothing depends on what is still unknown, so it can be anything.
  settle t = substType (Map.fromFoldable (concatMap anything (typeVars t))) t
  anything v
    | isRowMeta v = [ Tuple v TRowEmpty ]
    | isMeta v = [ Tuple v unitType ]
    | otherwise = []

-- Unknown types. No PureScript type variable starts with a question mark.

isMeta :: String -> Boolean
isMeta = isJust <<< stripPrefix (Pattern "?")

isRowMeta :: String -> Boolean
isRowMeta = isJust <<< stripPrefix (Pattern "?r")

numbered :: String -> I String
numbered name = do
  n <- gets _.next
  modify_ _ { next = n + 1 }
  pure (name <> show n)

fresh :: I Ty
fresh = TVar <$> numbered "?"

freshRow :: I Ty
freshRow = TVar <$> numbered "?r"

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
  let { vars, body } = splitForalls t
  let rows = rowVars body
  at <- for vars \v -> Tuple v <$> if elem v rows then freshRow else fresh
  pure { type_: substType (Map.fromFoldable at) body, at: filter (\(Tuple v _) -> elem v rows) at }

-- | Treats the variables of a `forall` as types that nothing is known about.
skolemize :: Ty -> I Ty
skolemize t = do
  let { vars, body } = splitForalls t
  at <- for vars \v -> Tuple v <<< TVar <$> numbered (v <> "'")
  pure (substType (Map.fromFoldable at) body)

unify :: Ty -> Ty -> I Unit
unify a b = do
  a' <- resolve a
  b' <- resolve b
  case a', b' of
    _, _ | a' == b' -> pure unit
    TVar x, _ | isMeta x -> solve x b'
    _, TVar y | isMeta y -> solve y a'
    TApp f x, TApp g y -> unify f g *> unify x y
    TRowCons _ _ _, TRowCons _ _ _ -> unifyRows a' b'
    TForAll _ _, TForAll _ _ -> do
      let x = splitForalls a'
      let y = splitForalls b'
      when (Array.length x.vars /= Array.length y.vars) (throwError (showTy a' <> " doesn't match " <> showTy b'))
      names <- for x.vars \_ -> TVar <$> numbered "'"
      unify (substType (Map.fromFoldable (zip x.vars names)) x.body) (substType (Map.fromFoldable (zip y.vars names)) y.body)
    _, _ -> throwError (showTy a' <> " doesn't match " <> showTy b')
  where
  solve v t
    | elem v (typeVars t) = throwError "a type that contains itself"
    | otherwise = modify_ \s -> s { solved = Map.insert v t s.solved }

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
  for_ x.fields \(Tuple l t) -> for_ (field l y.fields) (unify t)
  let onlyX = filter (\(Tuple l _) -> isNothing (field l y.fields)) x.fields
  let onlyY = filter (\(Tuple l _) -> isNothing (field l x.fields)) y.fields
  xRest <- resolve x.rest
  yRest <- resolve y.rest
  case xRest, yRest of
    TRowCons _ _ _, _ -> unify (build onlyX xRest) (build onlyY yRest)
    _, TRowCons _ _ _ -> unify (build onlyX xRest) (build onlyY yRest)
    _, _
      | xRest == yRest ->
          when (not (null onlyX) || not (null onlyY)) (throwError (showTy a <> " doesn't match " <> showTy b))
      | null onlyX && null onlyY -> unify xRest yRest
      | null onlyX -> unify xRest (build onlyY yRest)
      | null onlyY -> unify yRest (build onlyX xRest)
      | otherwise -> do
          rest <- freshRow
          unify xRest (build onlyY rest)
          unify yRest (build onlyX rest)

field :: String -> Array (Tuple String Ty) -> Maybe Ty
field l = map snd <<< find (\(Tuple l' _) -> l == l')

row :: Ty -> { fields :: Array (Tuple String Ty), rest :: Ty }
row = go []
  where
  go fields = case _ of
    TRowCons l t rest -> go (Array.snoc fields (Tuple l t)) rest
    rest -> { fields, rest }

build :: Array (Tuple String Ty) -> Ty -> Ty
build fields rest = foldr (\(Tuple l t) -> TRowCons l t) rest fields

-- Expressions

type Typed = { expr :: Expr, type_ :: Ty }

bind' :: String -> Ty -> Locals -> I Locals
bind' name t locals = do
  modify_ \s -> s { locals = Map.insert name t s.locals }
  pure (Map.insert name t locals)

known :: forall a. String -> Maybe a -> I a
known name = maybe (throwError ("the type of " <> name <> " isn't known")) pure

literalType :: forall a. Literal a -> I Ty
literalType = case _ of
  IntLit _ -> pure (prim "Int")
  NumberLit _ -> pure (prim "Number")
  StringLit _ -> pure (prim "String")
  CharLit _ -> pure (prim "Char")
  BoolLit _ -> pure (prim "Boolean")
  ArrayLit _ -> TApp (prim "Array") <$> fresh
  RecordLit fields -> record <$> traverse (traverse \_ -> fresh) fields <*> freshRow
  BrokenLit -> pure (prim "String")

synth :: Env -> Locals -> Expr -> I Typed
synth env locals expr = case expr of
  Local x -> do
    t <- known x (Map.lookup x locals)
    { expr, type_: _ } <<< _.type_ <$> instantiate t
  -- Stands in for whatever the compiler didn't bother to pass.
  Global _ (QName "Prim" "undefined") -> { expr, type_: _ } <$> fresh
  Global pos name@(QName home short) -> do
    { type_, at } <- instantiate =<< known (showQName name) (globalType env name)
    if null at || not (Map.member name env.groups) then pure { expr, type_ }
    else do
      use <- QName home <$> numbered (short <> "#")
      modify_ \s -> s { rows = Map.insert use { function: name, at } s.rows }
      pure { expr: Global pos use, type_ }
  Lit (ArrayLit xs) -> do
    t <- fresh
    xs' <- traverse (\x -> check env locals x t) xs
    pure { expr: Lit (ArrayLit xs'), type_: TApp (prim "Array") t }
  Lit (RecordLit fields) -> do
    fields' <- traverse (traverse (synth env locals)) fields
    pure { expr: Lit (RecordLit (map (map _.expr) fields')), type_: record (map (map _.type_) fields') TRowEmpty }
  Lit l -> { expr, type_: _ } <$> literalType l
  App f a -> do
    f' <- synth env locals f
    argument <- fresh
    result <- fresh
    t <- resolve f'.type_
    -- An argument's type can say `forall`, which unifying with something unknown would hide.
    { x, y } <- case t of
      TApp (TApp (TCon (QName "Prim" "Function")) x) y -> pure { x, y }
      _ -> { x: argument, y: result } <$ unify t (fn argument result)
    a' <- check env locals a x
    { type_ } <- instantiate =<< resolve y
    pure { expr: App f'.expr a', type_ }
  Abs x body -> do
    t <- fresh
    body' <- bind' x t locals >>= \inner -> synth env inner body
    pure { expr: Abs x body'.expr, type_: fn t body'.type_ }
  Accessor label e -> do
    e' <- synth env locals e
    { head, args } <- typeSpine <$> resolve e'.type_
    t <- case head of
      TCon c | Just { params, fields } <- classFields env c, Just t <- field label fields -> pure (substType (Map.fromFoldable (zip params args)) t)
      _ -> do
        t <- fresh
        rest <- freshRow
        unify e'.type_ (record [ Tuple label t ] rest)
        resolve t
    { type_ } <- instantiate t
    pure { expr: Accessor label e'.expr, type_ }
  Update e fields -> do
    e' <- synth env locals e
    old <- traverse (traverse \_ -> fresh) fields
    rest <- freshRow
    unify e'.type_ (record old rest)
    fields' <- traverse (traverse (synth env locals)) fields
    pure { expr: Update e'.expr (map (map _.expr) fields'), type_: record (map (map _.type_) fields') rest }
  _ -> do
    t <- fresh
    { expr: _, type_: t } <$> check env locals expr t

check :: Env -> Locals -> Expr -> Ty -> I Expr
check env locals expr expected = do
  t <- resolve expected
  case expr, t of
    _, TForAll _ _ -> check env locals expr =<< skolemize t
    Abs x body, TApp (TApp (TCon (QName "Prim" "Function")) a) b -> do
      inner <- bind' x a locals
      Abs x <$> check env inner body b
    Lit (RecordLit fields), TApp (TCon (QName "Prim" "Record")) r | { fields: types, rest: TRowEmpty } <- row r ->
      Lit <<< RecordLit <$> for fields \(Tuple label e) -> Tuple label <$> (check env locals e =<< known label (field label types))
    Let group body, _ -> do
      { inner, group: group' } <- checkGroup env locals group
      Let group' <$> check env inner body t
    Case scrutinees alts, _ -> do
      scrutinees' <- traverse (synth env locals) scrutinees
      Case (map _.expr scrutinees') <$> for alts \alt -> do
        inner <- foldM (\acc (Tuple b s) -> bindPattern env acc b s.type_) locals (zip alt.binders scrutinees')
        bodies <- for alt.bodies \b -> { guard: _, expr: _ }
          <$> traverse (\g -> check env inner g (prim "Boolean")) b.guard
          <*> check env inner b.expr t
        pure alt { bodies = bodies }
    _, _ -> do
      found <- synth env locals expr
      found.expr <$ unify found.type_ t

-- | A local function that works for any type may be used at several.
checkGroup :: Env -> Locals -> Group -> I { inner :: Locals, group :: Group }
checkGroup env locals g = do
  types <- traverse (\_ -> fresh) g.binds
  let names = map _.name g.binds
  let inside = if g.recursive then foldl (\m (Tuple n t) -> Map.insert n t m) locals (zip names types) else locals
  binds <- for (zip g.binds types) \(Tuple b t) -> b { expr = _ } <$> check env inside b.expr t
  general <- if Array.all isFunction g.binds then generalize locals types else traverse resolve types
  inner <- foldM (\acc (Tuple n t) -> bind' n t acc) locals (zip names general)
  pure { inner, group: g { binds = binds } }
  where
  isFunction b = case b.expr of
    Abs _ _ -> true
    _ -> g.recursive

generalize :: Locals -> Array Ty -> I (Array Ty)
generalize locals types = do
  inside <- traverse resolve types
  outside <- traverse resolve (Array.fromFoldable (Map.values locals))
  names <- for (filter (\v -> isMeta v && not (isRowMeta v)) (Array.nub (concatMap typeVars inside)) \\ concatMap typeVars outside) \v -> do
    name <- numbered "t'"
    modify_ \s -> s { solved = Map.insert v (TVar name) s.solved }
    pure name
  for inside \t -> resolve t <#> \t' -> foralls (filter (flip elem (typeVars t')) names) t'

bindPattern :: Env -> Locals -> Binder -> Ty -> I Locals
bindPattern env locals binder t = case binder of
  NullBinder -> pure locals
  VarBinder x -> bind' x t locals
  NamedBinder x b -> bind' x t locals >>= \inner -> bindPattern env inner b t
  LitBinder l -> do
    type_ <- literalType l
    unify t type_
    case l, type_ of
      ArrayLit bs, TApp _ item -> foldM (\acc b -> bindPattern env acc b item) locals bs
      RecordLit fields, TApp _ r -> foldM (\acc (Tuple (Tuple _ b) (Tuple _ t')) -> bindPattern env acc b t') locals (zip fields (row r).fields)
      _, _ -> pure locals
  CtorBinder name _ bs -> do
    { type_ } <- instantiate =<< known (showQName name) (globalType env name)
    let { args, result } = splitArrows type_
    unify result t
    foldM (\acc (Tuple b t') -> resolve t' >>= bindPattern env acc b) locals (zip bs args)
