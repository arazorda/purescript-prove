-- | Turns a definition into ones Lean can take as they are: local recursive
-- | functions move to the top level, and a function over open records gets a copy
-- | for each set of fields it is used with.
module PursProve.Elaborate (Copy, Definition, closeRows, elaborate) where

import Prelude

import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State (State, runState)
import Control.Monad.State.Class (modify_)
import Data.Argonaut.Core (stringify)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (all, any, concatMap, filter, foldl, foldr, null, (\\))
import Data.Array as Array
import Data.Either (Either(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.String (joinWith)
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..), fst)
import PursProve.CoreFn (Expr(..), Pos, QName(..), abstract, apply', everything, freeLocals, globals, rewrite, substitute, traverseParts)
import PursProve.Docs (Ty(..))
import PursProve.Env (Env, fn, foralls, rowVars, splitForalls, substType, typeOf, typeVars)
import PursProve.Infer (RowUse, infer)

type Definition = { name :: QName, pos :: Pos, type_ :: Ty, expr :: Expr }

-- | A version of a function over open records, for certain fields.
type Copy = { of_ :: QName, name :: QName, type_ :: Ty }

-- | The rest of an open record is one more field that nothing is known about, using a
-- | synthetic label that doesn't collide with any label already in the type.
closeRows :: Ty -> Ty
closeRows t = foralls vars (substType (Map.fromFoldable (map (\v -> Tuple v (TRowCons (restOf used v) (TVar v) TRowEmpty)) (rowVars body))) body)
  where
  { vars, body } = splitForalls t
  used = rowLabels body

rowLabels :: Ty -> Array String
rowLabels = case _ of
  TApp f a -> rowLabels f <> rowLabels a
  TForAll _ t -> rowLabels t
  TConstrained c t -> concatMap rowLabels c.args <> rowLabels t
  TRowCons l t r -> Array.cons l (rowLabels t <> rowLabels r)
  _ -> []

restOf :: Array String -> String -> String
restOf used v = go ("|" <> v)
  where
  go candidate = if Array.elem candidate used then go ("|" <> candidate) else candidate

-- | The definition, the local functions that move out of it, and the copies they use.
-- | Expects a type without open records.
elaborate :: Env -> Definition -> Either String { definitions :: Array Definition, copies :: Array Copy }
elaborate env definition@{ name: QName _ short } =
  if not (needed || any hasFunction inside) then Right untouched
  else case attempt of
    Left reason
      | needed -> Left ("couldn't work out the types inside " <> short <> ": " <> reason)
      | otherwise -> Right untouched
    done -> done
  where
  untouched = { definitions: [ definition ], copies: [] }
  inside = everything definition.expr
  needed = any isRecursive inside || any isOpen (globals definition.expr)
  hasFunction = case _ of
    Let group _ -> any isFunction group.binds
    _ -> false
  isRecursive = case _ of
    Let group _ -> group.recursive
    _ -> false
  isOpen name = maybe false (not <<< null <<< rowVars <<< _.body <<< splitForalls) (typeOf name env)
  attempt = do
    { expr, locals, rows } <- infer env definition.type_ definition.expr
    copies <- traverse (copyFor env) rows
    let
      renamed = expr # rewrite case _ of
        Global pos name | Just c <- Map.lookup name copies -> Global pos c.name
        e -> e
      Tuple result lifted = runState (runExceptT (liftFunctions definition.name locals renamed)) []
    rest <- result
    pure { definitions: Array.cons definition { expr = rest } lifted, copies: filter (\c -> c.name /= c.of_) (Array.fromFoldable copies) }

isFunction :: forall r. { expr :: Expr | r } -> Boolean
isFunction { expr } = case expr of
  Abs _ _ -> true
  _ -> false

copyFor :: Env -> RowUse -> Either String Copy
copyFor env { function: function@(QName home short), at } = do
  type_ <- maybe (Left ("the type of " <> short <> " isn't known")) Right (typeOf function env)
  rows <- traverse (traverse (map Array.sort <<< labels)) at
  let used = rowLabels type_
  if all (\(Tuple v ls) -> ls == [ restOf used v ]) rows then Right { of_: function, name: function, type_: closeRows type_ }
  else do
    let
      { vars, body } = splitForalls type_
      closed (Tuple v ls) = Tuple v (foldr (\l -> TRowCons l (TVar (v <> "." <> l))) TRowEmpty ls)
    Right
      { of_: function
      , name: QName home (short <> "{" <> joinWith ";" (map (\(Tuple v ls) -> v <> ":" <> stringify (encodeJson ls)) rows) <> "}")
      , type_: foralls ((vars \\ map fst rows) <> concatMap (\(Tuple v ls) -> map (\l -> v <> "." <> l) ls) rows)
          (substType (Map.fromFoldable (map closed rows)) body)
      }
  where
  labels = case _ of
    TRowEmpty -> Right []
    TRowCons l _ rest -> Array.cons l <$> labels rest
    _ -> Left ("it isn't clear which fields " <> short <> " is used with")

type L = ExceptT String (State (Array Definition))

liftFunctions :: QName -> Map String Ty -> Expr -> L Expr
liftFunctions (QName home short) locals = go
  where
  go = case _ of
    Let group rest | group.recursive || any isPolymorphic group.binds -> do
      let
        taken = Array.nub (concatMap (freeLocals <<< _.expr) group.binds) \\ map _.name group.binds
        moved b = QName home (short <> "." <> b.name)
        relink e = foldl (\acc b -> substitute b.name (apply' (Global b.pos (moved b)) (map Local taken)) acc) e group.binds
      types <- for taken typeOfLocal
      definitions <- for group.binds \b -> do
        own <- splitForalls <$> typeOfLocal b.name
        expr <- go (relink b.expr)
        let type_ = foldr fn own.body types
        pure { name: moved b, pos: b.pos, type_: foralls (typeVars type_) type_, expr: abstract taken expr }
      modify_ (_ <> definitions)
      go (relink rest)
    e -> traverseParts go e

  isPolymorphic b = isFunction b && maybe false (not <<< null <<< _.vars <<< splitForalls) (Map.lookup b.name locals)
  typeOfLocal x = maybe (throwError ("the type of " <> x <> " isn't known")) pure (Map.lookup x locals)
