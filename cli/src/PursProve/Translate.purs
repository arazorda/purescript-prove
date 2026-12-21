-- | Turns theorems, and the code they mention, into Lean.
-- |
-- | Only what a theorem reaches is translated. Anything that can't be translated
-- | faithfully fails the theorems that depend on it, and never becomes an assumption.
module PursProve.Translate
  ( Line
  , Loc
  , Loaded
  , Output
  , theoremsIn
  , translate
  ) where

import Prelude

import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State (State, runState)
import Control.Monad.State.Class (get, gets, modify_)
import Control.Monad.Trans.Class (lift)
import Data.Array (any, concat, concatMap, elem, filter, length, mapMaybe, mapWithIndex, null, snoc, uncons, zip, zipWith, (:))
import Data.Array as Array
import Data.Either (Either(..))
import Data.Enum (fromEnum)
import Data.Foldable (foldl, for_, lookup)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, isNothing, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (joinWith)
import Data.String as String
import Data.String.CodeUnits as CodeUnits
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..), fst, snd)
import PursProve.CoreFn (Alt, Bind, Binder(..), Body(..), Expr(..), Group, Literal(..), Module, Pos, QName(..), exprPos, noPos, showQName)
import PursProve.Docs (ClassUse, Docs, InstanceDecl, Ty(..), instanceAt)
import PursProve.Lean (foreignModel, foreignType, helpers, modelsIn, quote, root, shortcut, stringLit)

type Loaded = Map String { core :: Module, docs :: Docs }

-- | Where a line of Lean came from, to report its errors there.
type Loc = { path :: String, pos :: Pos, name :: QName }

type Line = { text :: String, loc :: Maybe Loc }

type Output =
  { lines :: Array Line
  , rejected :: Array { loc :: Loc, reason :: String }
  }

data Node
  = TypeNode QName
  | ClassNode QName
  | RecordNode (Array String)
  | ValueNode QName

derive instance Eq Node
derive instance Ord Node

data Status
  = InProgress
  | Failed String
  -- | The definitions a proof about this may unfold.
  | Done (Set String)

type St =
  { env :: Env
  , status :: Map Node Status
  , lines :: Array Line
  , uses :: Set String
  , types :: Array Node
  }

type M = ExceptT String (State St)

type Env =
  { modules :: Loaded
  , groups :: Map QName Group
  , members :: Map QName QName
  }

type Sig = { type_ :: Ty, instance_ :: Maybe InstanceDecl }

theoremName :: QName
theoremName = QName "Proof" "Theorem"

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
  }
  where
  entries = Array.fromFoldable (Map.values modules)

lookupIn :: forall a. (Docs -> Map String a) -> QName -> Env -> Maybe a
lookupIn table (QName home name) env = Map.lookup home env.modules >>= \m -> Map.lookup name (table m.docs)

lookupSig :: QName -> Env -> Maybe Sig
lookupSig name env = case lookupIn _.values name env of
  Just t -> Just { type_: t, instance_: Nothing }
  Nothing -> findInstance <#> \i ->
    { type_: Array.foldr TConstrained i.head i.deps, instance_: Just i }
  where
  findInstance = case lookupIn _.instances name env of
    Just i -> Just i
    Nothing -> do
      { binds } <- Map.lookup name env.groups
      let QName home short = name
      bound <- Array.find (\b -> b.name == short) binds
      lookupIn _.instances (QName home (instanceAt bound.pos)) env

-- Finding theorems

-- | Every theorem in a module, including private ones, which can't be checked.
theoremsIn :: { core :: Module, docs :: Docs } -> Array Loc
theoremsIn m = private <> exported
  where
  binds = concatMap _.binds m.core.groups
  loc name pos = { path: m.core.path, pos, name: QName m.core.name name }
  posOf name = maybe noPos _.pos (Array.find (\b -> b.name == name) binds)
  exported = do
    Tuple name t <- Map.toUnfoldable m.docs.values
    if (splitArrows t).result == TCon theoremName && m.core.name /= "Proof" then [ loc name (posOf name) ] else []
  private = do
    item <- binds
    if not (Map.member item.name m.docs.values) && m.core.name /= "Proof" && mentions item.expr then [ loc item.name item.pos ] else []
  mentions = case _ of
    Abs _ _ e -> mentions e
    Let _ _ e -> mentions e
    e -> case (spine e).head of
      Global _ (QName "Proof" "theorem") -> true
      _ -> false

translate :: Loaded -> Array Loc -> Output
translate modules theorems =
  { lines: final.lines
  , rejected: mapMaybe
      ( \(Tuple loc result) -> case result of
          Left reason -> Just { loc, reason }
          Right _ -> Nothing
      )
      (zip theorems results)
  }
  where
  Tuple results final = runState (traverse (\t -> runExceptT (need (ValueNode t.name))) theorems)
    { env: mkEnv modules, status: Map.empty, lines: [], uses: Set.empty, types: [] }

-- Emitting declarations on demand

emit :: Array Line -> M Unit
emit new = modify_ \s -> s { lines = s.lines <> new }

need :: Node -> M Unit
need node = do
  s <- get
  case Map.lookup node s.status of
    Just (Failed reason) -> throwError reason
    Just (Done defs) -> modify_ _ { uses = Set.union defs s.uses }
    Just InProgress -> case node of
      ValueNode _ -> pure unit
      _ | Array.last s.types == Just node -> pure unit
      _ -> throwError ("mutually recursive types aren't supported yet (" <> showNode node <> ")")
    Nothing -> do
      let
        isType = case node of
          ValueNode _ -> false
          _ -> true
      modify_ _ { uses = Set.empty, status = markAll s.env InProgress s.status, types = if isType then snoc s.types node else s.types }
      result <- lift (runExceptT (declare node))
      after <- get
      let
        status = case result of
          Left reason -> Failed reason
          Right _ -> Done after.uses
      modify_ _ { status = markAll s.env status after.status, uses = Set.union s.uses after.uses, types = s.types }
      case result of
        Left reason -> throwError reason
        Right _ -> pure unit
  where
  -- A recursive group is declared as one.
  markAll env status old = case node of
    ValueNode name@(QName home _) | Just group <- Map.lookup name env.groups ->
      foldl (\m b -> Map.insert (ValueNode (QName home b.name)) status m) old group.binds
    _ -> Map.insert node status old

showNode :: Node -> String
showNode = case _ of
  TypeNode n -> showQName n
  ClassNode n -> showQName n
  RecordNode labels -> "{ " <> joinWith ", " labels <> " }"
  ValueNode n -> showQName n

declare :: Node -> M Unit
declare = case _ of
  TypeNode name -> declareType name
  ClassNode name -> declareClass name
  RecordNode labels -> do
    for_ labels \l ->
      when (String.contains (String.Pattern "»") l || String.contains (String.Pattern "\n") l)
        (throwError ("the record label " <> show l <> " isn't supported"))
    let params = mapWithIndex (\i _ -> "t" <> show i) labels
    emit
      ( plain ("structure " <> recordName labels <> " " <> joinWith " " (map (\p -> "(" <> p <> " : Type)") params) <> " where")
          : zipWith (\l p -> plain ("  " <> quote l <> " : " <> p)) labels params
      )
  ValueNode name -> declareValue name

plain :: String -> Line
plain text = { text, loc: Nothing }

-- Names

globalName :: QName -> String
globalName (QName home name) = root <> dotted home <> "." <> quote name

dotted :: String -> String
dotted = joinWith "." <<< map quote <<< String.split (String.Pattern ".")

ctorName :: QName -> String -> String
ctorName (QName home ctor) typeName = globalName (QName home typeName) <> "." <> quote ctor

-- | Types and values share one namespace in Lean, so `a` the type becomes `A`.
typeVar :: String -> String
typeVar v = quote (String.toUpper (String.take 1 v) <> String.drop 1 v)

className :: QName -> String
className (QName home name) = globalName (QName home (name <> "$Dict"))

recordName :: Array String -> String
recordName labels = root <> quote ("{" <> joinWith ", " labels <> "}")

superField :: Int -> ClassUse -> String
superField i { class_: QName _ name } = name <> show i

-- Types

splitArrows :: Ty -> { vars :: Array String, args :: Array (Either ClassUse Ty), result :: Ty }
splitArrows = go { vars: [], args: [] }
  where
  go acc = case _ of
    TForAll v t -> go acc { vars = snoc acc.vars v } t
    TConstrained c t -> go acc { args = snoc acc.args (Left c) } t
    TApp (TApp (TCon (QName "Prim" "Function")) a) b -> go acc { args = snoc acc.args (Right a) } b
    result -> { vars: acc.vars, args: acc.args, result }

typeSpine :: Ty -> { head :: Ty, args :: Array Ty }
typeSpine = go []
  where
  go args = case _ of
    TApp f a -> go (a : args) f
    head -> { head, args }

substType :: Map String Ty -> Ty -> Ty
substType env = case _ of
  TVar v -> fromMaybe (TVar v) (Map.lookup v env)
  TApp f a -> TApp (substType env f) (substType env a)
  TForAll v t -> TForAll v (substType (Map.delete v env) t)
  TConstrained c t -> TConstrained c { args = map (substType env) c.args } (substType env t)
  TRowCons l t r -> TRowCons l (substType env t) (substType env r)
  t -> t

typeVars :: Ty -> Array String
typeVars = Array.nub <<< case _ of
  TVar v -> [ v ]
  TApp f a -> typeVars f <> typeVars a
  TForAll v t -> filter (_ /= v) (typeVars t)
  TConstrained c t -> concatMap typeVars c.args <> typeVars t
  TRowCons _ t r -> typeVars t <> typeVars r
  _ -> []

typeText :: Ty -> M String
typeText t = do
  env <- gets _.env
  let { head, args } = typeSpine t
  case head, args of
    TCon (QName "Prim" "Function"), [ a, b ] -> (\x y -> "(" <> x <> " → " <> y <> ")") <$> typeText a <*> typeText b
    TCon (QName "Prim" "Record"), [ row ] -> do
      fields <- closedRow env row
      let labels = map fst fields
      need (RecordNode labels)
      applied (recordName labels) <$> traverse (typeText <<< snd) fields
    TCon (QName "Proof" "Law"), [] -> pure "Prop"
    TCon (QName "Proof" name), _ -> throwError ("Proof." <> name <> " can only be used as the result of a theorem")
    TCon name, _
      | Just synonym <- lookupIn _.synonyms name env ->
          if length args < length synonym.params then throwError ("the type synonym " <> showQName name <> " is partially applied")
          else typeText (foldl TApp (substType (Map.fromFoldable (zip synonym.params args)) synonym.body) (Array.drop (length synonym.params) args))
      -- The type of an instance.
      | isJust (lookupIn _.classes name env) -> constraint { class_: name, args }
      | Just model <- foreignType name -> applied model <$> traverse typeText args
      | otherwise -> do
          need (TypeNode name)
          applied (globalName name) <$> traverse typeText args
    TVar v, _ -> applied (typeVar v) <$> traverse typeText args
    TForAll v inner, [] -> do
      kind <- kindOf v [ inner ]
      inner' <- typeText inner
      pure ("({" <> typeVar v <> " : " <> kind <> "} → " <> inner' <> ")")
    TConstrained c inner, [] -> (\x y -> "(" <> x <> " → " <> y <> ")") <$> constraint c <*> typeText inner
    TRowCons _ _ _, _ -> throwError "row types outside a record aren't supported"
    TOther tag, _ -> throwError ("this kind of type isn't supported (" <> tag <> ")")
    _, _ -> throwError "this type isn't supported"

applied :: String -> Array String -> String
applied f args = if null args then f else "(" <> joinWith " " (f : args) <> ")"

constraint :: ClassUse -> M String
constraint c = case c.class_ of
  QName "Prim" name -> throwError ("the " <> name <> " constraint isn't supported")
  _ -> do
    need (ClassNode c.class_)
    applied (className c.class_) <$> traverse typeText c.args

closedRow :: Env -> Ty -> M (Array (Tuple String Ty))
closedRow env = map (Array.sortWith fst) <<< go
  where
  go = case _ of
    TRowEmpty -> pure []
    TRowCons label t rest -> (Tuple label t : _) <$> go rest
    TVar _ -> throwError "functions over open records ({ a :: b | r }) aren't supported yet"
    t | { head: TCon name, args } <- typeSpine t, Just synonym <- lookupIn _.synonyms name env, length args == length synonym.params ->
      go (substType (Map.fromFoldable (zip synonym.params args)) synonym.body)
    _ -> throwError "this record type isn't supported"

-- | The docs leave kinds out, so they are read off how the variable is used.
kindOf :: String -> Array Ty -> M String
kindOf var types = do
  env <- gets _.env
  let arity = fromMaybe 0 (Array.last (Array.sort (concatMap (arities env [] var) types)))
  pure (joinWith " → " (Array.replicate (arity + 1) "Type"))

arities :: Env -> Array QName -> String -> Ty -> Array Int
arities env seen var t = case t of
  TForAll v inner -> if v == var then [] else arities env seen var inner
  TConstrained c inner -> constraintArities c <> arities env seen var inner
  TRowCons _ a r -> arities env seen var a <> arities env seen var r
  _ -> do
    let { head, args } = typeSpine t
    let nested = concatMap (arities env seen var) (filter (_ /= TVar var) args)
    case head of
      TVar v | v == var -> length args : nested
      TCon name | not (elem name seen) -> nested <> concat (zipWith (through name) (paramsOf name) args)
      TForAll _ _ -> arities env seen var head <> nested
      TConstrained _ _ -> arities env seen var head <> nested
      TRowCons _ _ _ -> arities env seen var head <> nested
      _ -> nested
  where
  constraintArities c = case lookupIn _.classes c.class_ env of
    Just decl -> concat (zipWith (\p a -> if a == TVar var then classArities c.class_ decl p else arities env seen var a) decl.params c.args)
    Nothing -> []
  classArities name decl p =
    if elem name seen then []
    else
      concatMap (\m -> arities env (snoc seen name) p m.type_) decl.members
        <> concatMap (\s -> arities env (snoc seen name) p (TConstrained s TRowEmpty)) decl.supers
  paramsOf name = case lookupIn _.datas name env, lookupIn _.synonyms name env of
    Just d, _ -> map (\p -> Tuple p (concatMap _.args d.ctors)) d.params
    _, Just s -> map (\p -> Tuple p [ s.body ]) s.params
    _, _ -> []
  through name (Tuple p bodies) a
    | a == TVar var = concatMap (arities env (snoc seen name) p) bodies
    | otherwise = []

typeBinders :: String -> String -> Array String -> Array Ty -> M String
typeBinders open close vars types = joinWith "" <$> for vars \v -> do
  kind <- kindOf v types
  pure (" " <> open <> typeVar v <> " : " <> kind <> close)

declareType :: QName -> M Unit
declareType name@(QName home short) = do
  env <- gets _.env
  case lookupIn _.datas name env of
    Nothing
      | maybe false (elem short <<< _.foreignTypes <<< _.docs) (Map.lookup home env.modules) ->
          throwError (showQName name <> " is a foreign type")
      | otherwise -> throwError (showQName name <> " isn't exported, so its definition can't be read")
    Just decl -> do
      let
        -- Without this, a type with hidden constructors would look empty, and
        -- anything can be proved about the values of an empty type.
        inCode = maybe 0 (length <<< filter isOurs <<< concatMap _.binds <<< _.groups <<< _.core) (Map.lookup home env.modules)
        isOurs b = case b.expr of
          Constructor _ t _ -> t == short
          _ -> false
        hidden = if decl.newtype_ then null decl.ctors else length decl.ctors /= inCode
      when hidden (throwError ("the constructors of " <> showQName name <> " aren't exported, so its definition can't be read"))
      params <- typeBinders "(" ")" decl.params (concatMap _.args decl.ctors)
      let self = joinWith " " (globalName name : map typeVar decl.params)
      if decl.newtype_ then do
        inner <- traverse typeText (concatMap _.args decl.ctors)
        emit [ plain ("abbrev " <> globalName name <> params <> " := " <> joinWith " " inner) ]
      else do
        ctors <- for decl.ctors \c -> do
          args <- traverse typeText c.args
          pure (plain ("  | " <> quote c.name <> " : " <> joinWith " → " (snoc args self)))
        emit
          ( [ plain ("inductive " <> globalName name <> params <> " where") ] <> ctors
              -- Trying every value of an enumeration is cheap, so proofs needn't spell it out.
              <> if Array.all (null <<< _.args) decl.ctors then [ plain ("attribute [grind cases] " <> globalName name) ] else []
          )

declareClass :: QName -> M Unit
declareClass name = do
  env <- gets _.env
  case lookupIn _.classes name env of
    Nothing -> throwError ("the class " <> showQName name <> " isn't exported or is built into the compiler")
    Just decl -> do
      let types = map _.type_ decl.members <> map (\s -> TConstrained s TRowEmpty) decl.supers
      params <- typeBinders "(" ")" decl.params types
      supers <- for (Array.mapWithIndex Tuple decl.supers) \(Tuple i s) -> do
        t <- constraint s
        pure (plain ("  " <> quote (superField i s) <> " : _root_.Unit → " <> t))
      members <- for decl.members \m -> do
        t <- typeText m.type_
        pure (plain ("  " <> quote m.name <> " : " <> t))
      emit (plain ("structure " <> className name <> params <> " where") : supers <> members)

-- Values

declareValue :: QName -> M Unit
declareValue name@(QName home _) = do
  env <- gets _.env
  case Map.lookup name env.groups of
    Nothing -> throwError (showQName name <> " is foreign code")
    Just group -> do
      let
        path = maybe "" _.core.path (Map.lookup home env.modules)
      sigs <- for group.binds \b -> case lookupSig (QName home b.name) env of
        Just sig -> pure { b, sig }
        Nothing -> throwError (home <> "." <> b.name <> " isn't exported, so its type can't be read")
      let instances = filter (isJust <<< _.sig.instance_) sigs
      if group.recursive && not (null instances) then do
        for_ sigs \{ b, sig } -> when (isNothing sig.instance_)
          (throwError (home <> "." <> b.name <> " and an instance refer to each other, which isn't supported yet"))
        declareRecursiveInstances env home path instances
      else do
        decls <- for sigs \{ b, sig } -> declareBind { path, pos: b.pos, name: QName home b.name } sig.type_ (inlineDicts env b.expr)
        case decls of
          [ one ] -> emit one
          _ -> emit ([ plain "mutual" ] <> concat decls <> [ plain "end" ])

use :: String -> M Unit
use def = modify_ \s -> s { uses = Set.insert def s.uses }

declareBind :: Loc -> Ty -> Expr -> M (Array Line)
declareBind loc signature expr = do
  let isTheorem = (splitArrows signature).result == TCon theoremName
  sig <- parameters signature expr
  let start keyword = keyword <> " " <> globalName loc.name <> sig.binders <> " : "
  if isTheorem then do
    let { head, args } = spine sig.body
    case head, args of
      Global _ (QName "Proof" "theorem"), [ law, reason ] | null sig.rest -> do
        statement <- expression law
        steps <- proof loc reason
        defs <- gets _.uses
        let tactic = closeGoal (Array.fromFoldable defs)
        pure
          ( { text: start "theorem" <> statement <> " := by", loc: Just loc }
              : map (\s -> { text: "  " <> (if s.closes then s.text <> tactic else s.text), loc: Just loc { pos = s.pos } }) steps
          )
      _, _ -> throwError "a theorem must have a single equation of the form `name args = theorem law reason`"
  else do
    result <- typeText sig.result
    body <- expression sig.body
    use (globalName loc.name)
    pure [ { text: start "def" <> result <> " := " <> body, loc: Just loc } ]

-- | Lean's automation, from the quickest to the most thorough. When none of it
-- | works, the last steps leave the simplified goal behind for the error message.
closeGoal :: Array String -> String
closeGoal defs = "first | " <> joinWith " | " (withHelpers <> [ "grind" <> list defs, "(simp_all" <> list defs <> "; done)", "(simp_all" <> list defs <> "; grind" <> list defs <> ")", "simp_all" <> list defs, "skip" ])
  where
  list names = if null names then "" else " [" <> joinWith ", " names <> "]"
  facts = helpers defs
  opaque = filter (\d -> not (elem d (modelsIn (joinWith " " defs)))) defs
  withHelpers = if null facts then [] else [ "grind" <> list (opaque <> facts) ]

-- | Moves leading lambdas into the declaration's binders, where Lean looks for
-- | the argument that a recursion shrinks.
parameters :: Ty -> Expr -> M { binders :: String, result :: Ty, body :: Expr, rest :: Array (Either ClassUse Ty) }
parameters signature expr = do
  let { vars, args, result } = splitArrows signature
  types <- typeBinders "{" "}" vars [ signature ]
  let
    go acc todo e = case uncons todo, e of
      Just { head, tail }, Abs _ x body -> do
        t <- either' constraint typeText head
        go (acc <> " (" <> quote x <> " : " <> t <> ")") tail body
      _, _ -> pure { binders: types <> acc, result: Array.foldr rebuild result todo, body: e, rest: todo }
  go "" args expr
  where
  rebuild (Left c) t = TConstrained c t
  rebuild (Right a) t = TApp (TApp (TCon (QName "Prim" "Function")) a) t
  either' f g = case _ of
    Left a -> f a
    Right b -> g b

-- | A recursive instance (`eq` on a list calls `eq` on its tail) becomes one
-- | recursive function per member, because Lean only accepts recursion that shrinks
-- | an argument.
declareRecursiveInstances :: Env -> String -> String -> Array { b :: Bind, sig :: Sig } -> M Unit
declareRecursiveInstances env home path instances = do
  parts <- for instances \{ b, sig } -> do
    instance_ <- maybe (throwError "not an instance") pure sig.instance_
    let { head, args: classArgs } = typeSpine instance_.head
    class_ <- case head of
      TCon c | Just decl <- lookupIn _.classes c env -> pure { name: c, decl }
      _ -> throwError ("the instance " <> home <> "." <> b.name <> " isn't supported")
    let { params, body } = peel (length instance_.deps) (inlineDicts env b.expr)
    fields <- case body of
      App _ _ (Global _ _) (Lit _ (RecordLit fs)) -> pure fs
      _ -> throwError ("the instance " <> home <> "." <> b.name <> " isn't supported")
    pure { b, instance_, class_, classArgs, params, fields }
  let
    lifted = Map.fromFoldable do
      p <- parts
      m <- p.class_.decl.members
      let QName classHome _ = p.class_.name
      pure (Tuple (Tuple (QName classHome m.name) (QName home p.b.name)) { arity: length p.params, name: QName home (p.b.name <> "." <> m.name) })
    relink = rewrite \e -> do
      let { head, args } = spine e
      case head, uncons args of
        Global pos member, Just { head: dict, tail }
          | { head: Global _ inst, args: dictArgs } <- spine dict
          , Just l <- Map.lookup (Tuple member inst) lifted
          , l.arity == length dictArgs -> Just (foldl (App pos false) (Global pos l.name) (dictArgs <> tail))
        _, _ -> Nothing
  modify_ \s -> s { status = foldl (\m l -> Map.insert (ValueNode l.name) InProgress m) s.status lifted }
  functions <- for parts \p -> for p.class_.decl.members \m -> do
    field <- maybe (throwError ("the instance " <> home <> "." <> p.b.name <> " isn't supported")) pure (lookup m.name p.fields)
    let
      memberType = substType (Map.fromFoldable (zip p.class_.decl.params p.classArgs)) m.type_
      signature = Array.foldr TConstrained memberType p.instance_.deps
      vars = filter (_ /= "") (typeVars signature)
    declareBind { path, pos: p.b.pos, name: QName home (p.b.name <> "." <> m.name) }
      (Array.foldr TForAll signature vars)
      (Array.foldr (Abs (exprPos field)) (relink field) p.params)
  emit case concat functions of
    [ one ] -> one
    many -> [ plain "mutual" ] <> concat many <> [ plain "end" ]
  for_ parts \p -> do
    let
      pos = p.b.pos
      isMember name = any (\m -> m.name == name) p.class_.decl.members
      fields = p.fields <#> \(Tuple label e) -> Tuple label
        if isMember label then foldl (App pos false) (Global pos (QName home (p.b.name <> "." <> label))) (map (Local pos) p.params)
        else relink e
      QName classHome classShort = p.class_.name
      whole = App pos false (Global pos (QName classHome (classShort <> "$Dict"))) (Lit pos (RecordLit fields))
      signature = Array.foldr TConstrained p.instance_.head p.instance_.deps
    line <- declareBind { path, pos, name: QName home p.b.name } (Array.foldr TForAll signature (typeVars signature))
      (Array.foldr (Abs pos) whole p.params)
    emit line

peel :: Int -> Expr -> { params :: Array String, body :: Expr }
peel n = go []
  where
  go params = case _ of
    Abs _ x body | length params < n -> go (snoc params x) body
    body -> { params, body }

-- Expressions

spine :: Expr -> { head :: Expr, args :: Array Expr }
spine = go []
  where
  go args = case _ of
    App _ _ f a -> go (a : args) f
    head -> { head, args }

-- | Rewrites top down wherever the function answers.
rewrite :: (Expr -> Maybe Expr) -> Expr -> Expr
rewrite f = go
  where
  go e = descend (fromMaybe e (f e))
  descend = case _ of
    Lit p l -> Lit p case l of
      ArrayLit xs -> ArrayLit (map go xs)
      RecordLit fs -> RecordLit (map (map go) fs)
      other -> other
    App p s a b -> App p s (go a) (go b)
    Abs p x b -> Abs p x (go b)
    Let p gs b -> Let p (map (\g -> g { binds = map (\i -> i { expr = go i.expr }) g.binds }) gs) (go b)
    Case p ss alts -> Case p (map go ss) (map (\a -> a { body = goBody a.body }) alts)
    Accessor p l e -> Accessor p l (go e)
    Update p e fs -> Update p (go e) (map (map go) fs)
    e -> e
  goBody = case _ of
    Plain e -> Plain (go e)
    Guarded gs -> Guarded (map (\g -> { guard: go g.guard, expr: go g.expr }) gs)

-- | Safe without renaming, because the compiler gives every local its own name.
substitute :: String -> Expr -> Expr -> Expr
substitute name e = rewrite case _ of
  Local _ x | x == name -> Just e
  _ -> Nothing

-- | The compiler names instance applications (`eq1 = eq dictEq`) to share them.
-- | Putting them back keeps goals readable.
inlineDicts :: Env -> Expr -> Expr
inlineDicts env = rewrite step
  where
  step = case _ of
    Let p groups body | Just { head, tail } <- uncons groups -> case head of
      { recursive: false, binds: [ { name, expr: e@(App _ true _ _) } ] } ->
        let
          rest = if null tail then body else Let p tail body
          replaced = substitute name e rest
        in
          Just (fromMaybe replaced (step replaced))
      _ -> Nothing
    Global _ name | Just { binds: [ { expr: e@(App _ true _ _) } ] } <- Map.lookup name env.groups, isNothing (lookupSig name env) -> Just e
    _ -> Nothing

expression :: Expr -> M String
expression expr = do
  env <- gets _.env
  case expr of
    Local _ x -> pure (quote x)
    Lit _ l -> literal l
    Abs _ x body -> (\b -> "(fun " <> quote x <> " => " <> b <> ")") <$> expression body
    Let _ groups body -> do
      binds <- for groups \g -> case g.recursive, g.binds of
        false, [ b ] -> (\e -> "let " <> quote b.name <> " := " <> e <> "; ") <$> expression b.expr
        _, _ -> throwError ("the local recursive function " <> joinWith ", " (map _.name g.binds) <> " isn't supported yet; move it to the top level")
      (\b -> "(" <> joinWith "" binds <> b <> ")") <$> expression body
    Case _ scrutinees alts -> do
      ss <- traverse expression scrutinees
      caseOf ss alts
    Accessor _ label e -> (\x -> x <> "." <> quote label) <$> expression e
    Update _ e fields -> do
      base <- expression e
      new <- traverse fieldText fields
      pure ("{ " <> base <> " with " <> joinWith ", " new <> " }")
    Constructor _ _ name -> throwError ("unexpected constructor " <> name)
    _ -> do
      let { head, args } = spine expr
      case head of
        Global _ name -> global env name args
        _ -> applied <$> expression head <*> traverse expression args

fieldText :: Tuple String Expr -> M String
fieldText (Tuple label e) = (\x -> quote label <> " := " <> x) <$> expression e

literal :: Literal Expr -> M String
literal = case _ of
  IntLit n -> pure ("(" <> n <> " : _root_.Int32)")
  BoolLit b -> pure (show b)
  StringLit s -> pure (stringLit s)
  CharLit c -> charLit c
  ArrayLit xs -> (\ys -> "[" <> joinWith ", " ys <> "]") <$> traverse expression xs
  RecordLit fields -> do
    let labels = Array.sort (map fst fields)
    need (RecordNode labels)
    new <- traverse fieldText fields
    pure ("({ " <> joinWith ", " new <> " } : " <> joinWith " " (recordName labels : map (const "_") labels) <> ")")
  OtherLit what -> throwError (what <> " values aren't supported")

charLit :: String -> M String
charLit c = case CodeUnits.toChar c of
  Just ch -> pure ("(" <> show (fromEnum ch) <> " : _root_.UInt16)")
  Nothing -> throwError "this Char isn't supported"

global :: Env -> QName -> Array Expr -> M String
global env name args = do
  text <- globalText env name args
  for_ (modelsIn text) use
  pure text

globalText :: Env -> QName -> Array Expr -> M String
globalText env name@(QName home short) args = case home, short, args of
  "Prim", "undefined", [] -> pure "_root_.Unit.unit"
  "Proof", "equals", [ a, b ] -> (\x y -> "(" <> x <> " = " <> y <> ")") <$> expression a <*> expression b
  "Proof", "holds", [ a ] -> (\x -> "(" <> x <> " = true)") <$> expression a
  "Proof", "implies", [ a, b ] -> (\x y -> "(" <> x <> " → " <> y <> ")") <$> expression a <*> expression b
  "Proof", _, _ -> throwError ("Proof." <> short <> " can't be used here")
  _, _, _
    | Just { head: dict, tail } <- uncons args, Global _ inst <- dict -> do
        rest <- traverse expression tail
        case shortcut' inst rest of
          Just text -> pure text
          Nothing -> ordinary
    | otherwise -> ordinary
  where
  -- The table goes by short names, so make sure they are Prelude's.
  shortcut' inst rest =
    if elem home [ "Data.Eq", "Data.Ord", "Data.Semiring", "Data.Ring", "Data.EuclideanRing", "Data.HeytingAlgebra", "Control.Category", "Control.Semigroupoid" ] then shortcut name inst rest
    else Nothing
  ordinary
    | Just model <- foreignModel name = applied model <$> traverse expression args
    | Just class_ <- Map.lookup name env.members = do
        need (ClassNode class_)
        applied (className class_ <> "." <> quote short) <$> traverse expression args
    | Just class_ <- String.stripSuffix (String.Pattern "$Dict") short = case args of
        [ Lit _ (RecordLit fields) ] -> do
          need (ClassNode (QName home class_))
          new <- traverse fieldText fields
          pure ("{ " <> joinWith ", " new <> " }")
        _ -> throwError ("the instance of " <> class_ <> " isn't supported")
    | Just type' <- constructorOf env name = do
        need (TypeNode (QName home type'.name))
        rest <- traverse expression args
        if type'.newtype_ then pure case uncons rest of
          Nothing -> "(fun x => x)"
          Just { head, tail } -> applied head tail
        else pure (applied (ctorName name type'.name) rest)
    | otherwise = do
        need (ValueNode name)
        applied (globalName name) <$> traverse expression args

constructorOf :: Env -> QName -> Maybe { name :: String, newtype_ :: Boolean }
constructorOf env (QName home ctor) = do
  m <- Map.lookup home env.modules
  Tuple name decl <- Array.find (\(Tuple _ d) -> any (\c -> c.name == ctor) d.ctors) (Map.toUnfoldable m.docs.datas)
  pure { name, newtype_: decl.newtype_ }

-- | When every guard of an alternative fails, matching goes on with the ones after
-- | it. The unguarded ones before it are repeated, though they can't match, because
-- | Lean wants to see all cases covered.
caseOf :: Array String -> Array Alt -> M String
caseOf scrutinees = go []
  where
  go before alts = do
    { arms } <- walk before alts []
    pure ("(match " <> joinWith ", " scrutinees <> " with " <> joinWith " " arms <> ")")

  walk before alts arms = case uncons alts of
    Nothing -> pure { arms }
    Just { head: alt, tail } -> do
      { patterns, tests } <- patternsOf alt.binders
      case alt.body, tests of
        Plain e, [] -> do
          body <- expression e
          walk (snoc before (arm patterns body)) tail (snoc arms (arm patterns body))
        _, _ -> do
          let
            guards = case alt.body of
              Plain e -> [ { guard: Nothing, expr: e } ]
              Guarded gs -> map (\g -> { guard: if isTrue g.guard then Nothing else Just g.guard, expr: g.expr }) gs
          rest <- rematch before tail
          inner <- chain guards rest
          let body = if null tests then inner else "(if " <> joinWith " ∧ " tests <> " then " <> inner <> " else " <> rest <> ")"
          let arms' = snoc arms (arm patterns body)
          if catchesAll patterns then pure { arms: arms' } else walk before tail arms'

  rematch before tail
    | null before && null tail = pure "MISSING_CASE"
    | otherwise = do
        { arms } <- walk before tail before
        pure ("(match " <> joinWith ", " scrutinees <> " with " <> joinWith " " arms <> ")")

  chain guards rest = case uncons guards of
    Nothing -> pure rest
    Just { head: { guard: Nothing, expr } } -> expression expr
    Just { head: { guard: Just g, expr }, tail } -> do
      test <- expression g
      yes <- expression expr
      no <- chain tail rest
      pure ("(if " <> test <> " then " <> yes <> " else " <> no <> ")")

  -- Nothing after a row of plain variables is reachable in Lean's match.
  catchesAll = Array.all (\p -> String.contains (String.Pattern "LIT") p && not (String.contains (String.Pattern " ") p) || p == "_")

  arm patterns body = "| " <> joinWith ", " patterns <> " => " <> body

  isTrue = case _ of
    Lit _ (BoolLit true) -> true
    Global _ (QName "Data.Boolean" "otherwise") -> true
    _ -> false

-- | Lean can't match on Int32 or UInt16 literals, so those become tests on a
-- | fresh variable. PureScript variables can't start with a capital.
patternsOf :: Array Binder -> M { patterns :: Array String, tests :: Array String }
patternsOf binders = do
  parts <- traverse (\(Tuple i b) -> pattern ("LIT" <> show i) b) (mapWithIndex Tuple binders)
  pure { patterns: map _.text parts, tests: concatMap _.tests parts }

pattern :: String -> Binder -> M { text :: String, tests :: Array String }
pattern fresh = case _ of
  NullBinder -> pure { text: "_", tests: [] }
  VarBinder x -> pure { text: quote x, tests: [] }
  NamedBinder x b -> do
    p <- pattern fresh b
    pure p { text = quote x <> "@" <> p.text }
  LitBinder l -> case l of
    BoolLit b -> pure { text: show b, tests: [] }
    IntLit n -> pure { text: fresh, tests: [ fresh <> " = (" <> n <> " : _root_.Int32)" ] }
    StringLit s -> pure { text: fresh, tests: [ fresh <> " = " <> stringLit s ] }
    CharLit c -> charLit c <#> \t -> { text: fresh, tests: [ fresh <> " = " <> t ] }
    ArrayLit bs -> do
      ps <- nested bs
      pure { text: "[" <> joinWith ", " (map _.text ps) <> "]", tests: concatMap _.tests ps }
    RecordLit fields -> do
      ps <- nested (map snd fields)
      pure
        { text: if null fields then "_" else "{ " <> joinWith ", " (zipWith (\(Tuple label _) p -> quote label <> " := " <> p.text) fields ps) <> ", .. }"
        , tests: concatMap _.tests ps
        }
    OtherLit what -> throwError (what <> " patterns aren't supported")
  CtorBinder ctor@(QName home _) typeName args -> do
    env <- gets _.env
    need (TypeNode (QName home typeName))
    ps <- nested args
    let tests = concatMap _.tests ps
    pure case constructorOf env ctor, ps of
      Just { newtype_: true }, [ p ] -> p
      _, _ -> { text: "(" <> joinWith " " (ctorName ctor typeName : map _.text ps) <> ")", tests }
  where
  nested bs = traverse (\(Tuple i b) -> pattern (fresh <> "_" <> show i) b) (mapWithIndex Tuple bs)

-- Proofs

type Step = { text :: String, pos :: Pos, closes :: Boolean }

proof :: Loc -> Expr -> M (Array Step)
proof loc = go ""
  where
  go indent expr = do
    let pos = exprPos expr
    case expr of
      -- The compiler names what `case` looks at.
      Let p groups body | Just { head: { recursive: false, binds: [ b ] }, tail } <- uncons groups ->
        go indent (substitute b.name b.expr (if null tail then body else Let p tail body))
      Case _ scrutinees alts -> do
        ss <- for (mapWithIndex Tuple scrutinees) \(Tuple i s) -> do
          text <- expression s
          pure case s of
            Local _ _ -> text
            _ -> "case" <> show i <> " : " <> text
        arms <- for alts \alt -> do
          { patterns, tests } <- patternsOf alt.binders
          case alt.body, tests of
            Plain e, [] -> do
              inner <- go (indent <> "  ") e
              pure ({ text: indent <> "| " <> joinWith ", " patterns <> " =>", pos: exprPos e, closes: false } : inner)
            _, _ -> throwError "the cases of a proof can't use guards or number, string or character patterns; use `case x == 0 of` instead"
        pure ({ text: indent <> "match " <> joinWith ", " ss <> " with", pos, closes: false } : concat arms)
      _ -> case spine expr of
        { head: Global _ (QName "Proof" "qed"), args: [] } -> pure [ { text: indent, pos, closes: true } ]
        { head: Global _ (QName "Proof" "by"), args: [ Lit _ (ArrayLit facts) ] } -> do
          used <- for (mapWithIndex Tuple facts) \(Tuple i fact) -> do
            text <- expression fact
            pure { text: indent <> "have used" <> show (i + 1) <> " := " <> text, pos: exprPos fact, closes: false }
          pure (snoc used { text: indent, pos, closes: true })
        _ -> throwError ("the proof of " <> showQName loc.name <> " must be built from `case`, `qed` and `by [...]`")
