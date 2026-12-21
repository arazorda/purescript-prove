-- | Turns a definition into ones Lean can take as they are: local recursive
-- | functions move to the top level, and a function over open records gets a copy
-- | for each set of fields it is used with.
module PursProve.Elaborate
  ( Definition
  , Elaborated
  , closeRows
  , elaborate
  ) where

import Prelude

import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State (State, runState)
import Control.Monad.State.Class (modify_)
import Data.Array (any, concatMap, elem, filter, null, uncons)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set as Set
import Data.String (joinWith)
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..), fst)
import PursProve.CoreFn (Bind, Body(..), Expr(..), Literal(..), Pos, QName(..))
import PursProve.Docs (Ty(..))
import PursProve.Env (Env, fn, foralls, lookupSig, rowVars, stripForalls, substType, typeVars)
import PursProve.Expr (abstract, applyTo, freeLocals, globals, rewrite, substitute)
import PursProve.Infer (Inferred, infer)

type Definition = { name :: QName, pos :: Pos, type_ :: Ty, expr :: Expr }

type Elaborated =
  { expr :: Expr
  -- | Local functions, in the groups they were defined in.
  , lifted :: Array { recursive :: Boolean, definitions :: Array Definition }
  -- | Copies of functions over open records.
  , copies :: Array { of_ :: QName, name :: QName, type_ :: Ty }
  }

-- | The rest of an open record is one more field that nothing is known about. No
-- | label can clash with it, because a label holds no bar unless it is quoted.
closeRows :: Ty -> Ty
closeRows t = foralls vars (substType (Map.fromFoldable (map (\v -> Tuple v (TRowCons (restOf v) (TVar v) TRowEmpty)) (rowVars body))) body)
  where
  { vars, body } = stripForalls t

restOf :: String -> String
restOf v = "|" <> v

-- | Expects a type without open records.
elaborate :: Env -> Definition -> Either String Elaborated
elaborate env definition =
  if not (needed || helpful) then Right untouched
  else case attempt of
    Left reason
      | needed -> Left ("couldn't work out the types inside " <> short <> ": " <> reason)
      | otherwise -> Right untouched
    Right done -> Right done
  where
  QName _ short = definition.name
  untouched = { expr: definition.expr, lifted: [], copies: [] }
  needed = hasLet _.recursive definition.expr || any isOpen (globals definition.expr)
  helpful = hasLet (any (isFunction <<< _.expr) <<< _.binds) definition.expr
  isOpen name = maybe false (not <<< null <<< rowVars <<< _.body <<< stripForalls <<< _.type_) (lookupSig name env)
  attempt = do
    inferred <- infer env definition.type_ definition.expr
    copies <- traverse (\use -> copyFor env use.function use.at) inferred.rows
    let
      renamed = inferred.expr # rewrite case _ of
        Global pos name | Just c <- Map.lookup name copies -> Just (Global pos c.name)
        _ -> Nothing
      Tuple result lifted = runState (runExceptT (lift' definition.name inferred renamed)) []
    expr <- result
    pure { expr, lifted, copies: filter (\c -> c.name /= c.of_) (Array.fromFoldable (Map.values copies)) }

isFunction :: Expr -> Boolean
isFunction = case _ of
  Abs _ _ _ -> true
  _ -> false

hasLet :: ({ recursive :: Boolean, binds :: Array Bind } -> Boolean) -> Expr -> Boolean
hasLet f = go
  where
  go = case _ of
    Let _ groups body -> any f groups || any (any (go <<< _.expr) <<< _.binds) groups || go body
    Abs _ _ e -> go e
    App _ _ a b -> go a || go b
    Case _ scrutinees alts -> any go scrutinees || any (inBody <<< _.body) alts
    Accessor _ _ e -> go e
    Update _ e fields -> go e || any (\(Tuple _ x) -> go x) fields
    Lit _ (ArrayLit xs) -> any go xs
    Lit _ (RecordLit fields) -> any (\(Tuple _ x) -> go x) fields
    _ -> false
  inBody = case _ of
    Plain e -> go e
    Guarded gs -> any (\g -> go g.guard || go g.expr) gs

copyFor :: Env -> QName -> Array (Tuple String Ty) -> Either String { of_ :: QName, name :: QName, type_ :: Ty }
copyFor env function@(QName home short) at = do
  type_ <- maybe (Left ("the type of " <> short <> " isn't known")) (Right <<< _.type_) (lookupSig function env)
  rows <- for at \(Tuple v row) -> Tuple v <$> labels row
  if Array.all (\(Tuple v ls) -> ls == [ restOf v ]) rows then Right { of_: function, name: function, type_: closeRows type_ }
  else do
    let
      { vars, body } = stripForalls type_
      closed = substType (Map.fromFoldable (map (\(Tuple v ls) -> Tuple v (Array.foldr (\l -> TRowCons l (TVar (v <> "." <> l))) TRowEmpty ls)) rows)) body
      kept = filter (\v -> not (elem v (map fst rows))) vars
      name = short <> "{" <> joinWith ";" (map (\(Tuple v ls) -> v <> ":" <> joinWith "," ls) rows) <> "}"
    Right
      { of_: function
      , name: QName home name
      , type_: foralls (kept <> concatMap (\(Tuple v ls) -> map (\l -> v <> "." <> l) ls) rows) closed
      }
  where
  labels = map Array.sort <<< go []
  go found = case _ of
    TRowEmpty -> Right found
    TRowCons l _ rest -> go (Array.snoc found l) rest
    _ -> Left ("it isn't clear which fields " <> short <> " is used with")

type L = ExceptT String (State (Array { recursive :: Boolean, definitions :: Array Definition }))

lift' :: QName -> Inferred -> Expr -> L Expr
lift' (QName home short) { locals, repeated } = go
  where
  go = case _ of
    Let pos groups body | Just { head, tail } <- uncons groups -> do
      let rest = if null tail then body else Let pos tail body
      if head.recursive || any polymorphic head.binds then do
        let
          names = map _.name head.binds
          taken = filter (\x -> not (elem x names)) (Array.nub (concatMap (freeLocals <<< _.expr) head.binds))
          moved name = QName home (short <> "." <> name)
          call b = applyTo b.pos (Global b.pos (moved b.name)) (map (Local b.pos) taken)
          relink e = foldl (\acc b -> substitute b.name (call b) acc) e head.binds
        types <- for taken typeOf
        definitions <- for head.binds \b -> do
          own <- stripForalls <$> typeOf b.name
          expr <- go (relink b.expr)
          let type_ = Array.foldr fn own.body types
          pure { name: moved b.name, pos: b.pos, type_: foralls (typeVars type_) type_, expr: abstract b.pos taken expr }
        modify_ (flip Array.snoc { recursive: head.recursive, definitions })
        go (relink rest)
      else do
        binds <- for head.binds \b -> (\e -> b { expr = e }) <$> go b.expr
        rest' <- go rest
        pure case rest' of
          Let _ more inner | not (null tail) -> Let pos (Array.cons (head { binds = binds }) more) inner
          _ -> Let pos [ head { binds = binds } ] rest'
    Let _ _ body -> go body
    Lit pos l -> Lit pos <$> case l of
      ArrayLit xs -> ArrayLit <$> traverse go xs
      RecordLit fields -> RecordLit <$> traverse (traverse go) fields
      other -> pure other
    App pos flag f a -> App pos flag <$> go f <*> go a
    Abs pos x e -> Abs pos x <$> go e
    Case pos scrutinees alts -> Case pos <$> traverse go scrutinees <*> for alts \alt -> do
      body <- case alt.body of
        Plain e -> Plain <$> go e
        Guarded gs -> Guarded <$> for gs \g -> { guard: _, expr: _ } <$> go g.guard <*> go g.expr
      pure (alt { body = body })
    Accessor pos label e -> Accessor pos label <$> go e
    Update pos e fields -> Update pos <$> go e <*> traverse (traverse go) fields
    e -> pure e

  polymorphic b = isFunction b.expr && maybe false (not <<< null <<< _.vars <<< stripForalls) (Map.lookup b.name locals)

  typeOf x
    | Set.member x repeated = throwError ("there is more than one " <> x)
    | otherwise = maybe (throwError ("the type of " <> x <> " isn't known")) pure (Map.lookup x locals)
