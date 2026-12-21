-- | Turns theorems, and the code they mention, into Lean.
-- |
-- | Only what a theorem reaches is translated. Anything that can't be translated
-- | faithfully fails the theorems that depend on it, and never becomes an assumption.
module PursProve.Translate
  ( Line
  , Loc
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
import Data.Foldable (foldl, for_, lookup, traverse_)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, isNothing, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (Pattern(..), joinWith, stripPrefix)
import Data.String as String
import Data.String.CodeUnits as CodeUnits
import Data.String.Regex (replace) as Regex
import Data.String.Regex.Flags (global) as Regex
import Data.String.Regex.Unsafe (unsafeRegex)
import Data.Traversable (for, sequence, traverse)
import Data.Tuple (Tuple(..), fst, snd)
import PursProve.CoreFn (Alt, Bind, Binder(..), Body(..), Expr(..), Literal(..), Module, Pos, QName(..), exprPos, noPos, showQName)
import PursProve.Docs (DataDecl, Docs, Ty(..))
import PursProve.Elaborate (Definition, closeRows, elaborate)
import PursProve.Env (Env, Loaded, Sig, classFields, constructorOf, dataDecl, fn, foralls, lookupIn, lookupSig, mkEnv, normalType, splitArrows, substType, typeGroup, typeSpine)
import PursProve.Expr (abstract, applyTo, beta, freeLocals, globals, mentions, rewrite, rewriteOnce, settle, spine, substitute)
import PursProve.Known (known)
import PursProve.Lean (foreignModel, foreignNeeds, foreignType, foreignValue, helpers, laws, quote, root, shortcut, stringLit)
import PursProve.RecordInstances as RecordInstances
import PursProve.Models (equationsFor, handling, modelsIn)
import PursProve.Measure (Measure(..), Param, helpersOf, isStructural, measures)

-- | Where a line of Lean came from, to report its errors there.
type Loc = { path :: String, pos :: Pos, name :: QName }

type Line = { text :: String, loc :: Maybe Loc }

type Output =
  { lines :: Array Line
  , rejected :: Array { loc :: Loc, reason :: String }
  -- | Foreign functions that theorems rely on, but nothing is known about.
  , assumed :: Array QName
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
  , assumed :: Array QName
  -- | Definitions that Lean's simplifier could unfold forever.
  , looping :: Set String
  -- | Definitions with equations to use in place of their own.
  , equations :: Map String (Array String)
  -- | Functions that were local, so that a proof can't be about them directly.
  , inner :: Set String
  -- | Whether matches record what they looked at, for proofs that a recursion ends.
  , remember :: Boolean
  -- | Lemmas that a function doesn't return more than it's given.
  , shrinking :: Map QName (Array String)
  }

type M = ExceptT String (State St)

theoremName :: QName
theoremName = QName "Proof" "Theorem"

-- Finding theorems

-- | Every theorem in a module.
theoremsIn :: { core :: Module, docs :: Docs } -> Array Loc
theoremsIn m = untyped <> typed
  where
  binds = concatMap _.binds m.core.groups
  loc name pos = { path: m.core.path, pos, name: QName m.core.name name }
  posOf name = maybe noPos _.pos (Array.find (\b -> b.name == name) binds)
  typed = do
    Tuple name t <- Map.toUnfoldable m.docs.values
    if endsInTheorem t && m.core.name /= "Proof" then [ loc name (posOf name) ] else []
  endsInTheorem = case _ of
    TForAll _ t -> endsInTheorem t
    TConstrained _ t -> endsInTheorem t
    TApp (TApp (TCon (QName "Prim" "Function")) _) t -> endsInTheorem t
    t -> t == TCon theoremName
  -- Nothing says what type these have, so they will fail, but not silently.
  untyped = do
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
  , assumed: final.assumed
  , rejected: mapMaybe
      ( \(Tuple loc result) -> case result of
          Left reason -> Just { loc, reason }
          Right _ -> Nothing
      )
      (zip theorems results)
  }
  where
  Tuple results final = runState (traverse (\t -> runExceptT (need (ValueNode t.name))) theorems)
    { env: mkEnv modules, status: Map.empty, lines: [], uses: Set.empty, types: [], assumed: [], looping: Set.empty, equations: equationsFor, inner: Set.empty, remember: false, shrinking: Map.empty }

-- Emitting declarations on demand

emit :: Array Line -> M Unit
emit new = modify_ \s -> s { lines = s.lines <> new }

need :: Node -> M Unit
need node = do
  s <- get
  case Map.lookup node s.status of
    Just (Failed reason) -> throwError reason
    Just (Done defs) -> modify_ _ { uses = Set.union defs s.uses }
    Just InProgress -> case node, Array.last s.types of
      ValueNode _, _ -> pure unit
      TypeNode name, Just (TypeNode current) | name == current || elem name (typeGroup s.env current) -> pure unit
      _, _ -> throwError (showNode node <> " and a class or record refer to each other, which isn't supported")
    Nothing -> do
      let
        isType = case node of
          ValueNode _ -> false
          _ -> true
      -- Types that refer to each other are declared together, so finding one of them
      -- again inside is fine.
      modify_ _ { uses = Set.empty, remember = false, status = markAll s.env InProgress s.status, types = if isType then snoc s.types node else s.types }
      result <- lift (runExceptT (declare node))
      after <- get
      let
        status = case result of
          Left reason -> Failed reason
          Right _ -> Done after.uses
      modify_ _ { status = markAll s.env status after.status, uses = Set.union s.uses after.uses, types = s.types, remember = s.remember }
      case result of
        Left reason -> throwError reason
        Right _ -> pure unit
  where
  -- A recursive group is declared as one.
  markAll env status old = case node of
    ValueNode name@(QName home _) | Just group <- Map.lookup name env.groups ->
      foldl (\m b -> Map.insert (ValueNode (QName home b.name)) status m) old group.binds
    TypeNode name -> foldl (\m n -> Map.insert (TypeNode n) status m) (Map.insert node status old) (typeGroup env name)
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
      when (String.contains (Pattern "»") l || String.contains (Pattern "\n") l)
        (throwError ("the record label " <> show l <> " isn't supported"))
    let params = mapWithIndex (\i _ -> "t" <> show i) labels
    emit
      ( plain ("@[ext, grind ext] structure " <> recordName labels <> " " <> joinWith " " (map (\p -> "(" <> p <> " : Type)") params) <> " where")
          : zipWith (\l p -> plain ("  " <> quote l <> " : " <> p)) labels params
      )
  ValueNode name -> declareValue name

plain :: String -> Line
plain text = { text, loc: Nothing }

-- Names

globalName :: QName -> String
globalName (QName home name) = root <> dotted home <> "." <> quote name

dotted :: String -> String
dotted = joinWith "." <<< map quote <<< String.split (Pattern ".")

ctorName :: QName -> String -> String
ctorName (QName home ctor) typeName = globalName (QName home typeName) <> "." <> quote ctor

shortName :: QName -> String
shortName (QName _ name) = name

-- | Types and values share one namespace in Lean, so `a` the type becomes `A`.
typeVar :: String -> String
typeVar v = quote (String.toUpper (String.take 1 v) <> String.drop 1 v)

className :: QName -> String
className (QName home name) = globalName (QName home (name <> "$Dict"))

recordName :: Array String -> String
recordName labels = root <> quote ("{" <> joinWith ", " labels <> "}")

-- Types

-- | Expects a normal type.
typeText :: Ty -> M String
typeText t = do
  env <- gets _.env
  let { head, args } = typeSpine t
  case head, args of
    TCon (QName "Prim" "Function"), [ a, b ] -> (\x y -> "(" <> x <> " → " <> y <> ")") <$> typeText a <*> typeText b
    TCon (QName "Prim" "Function"), [ a ] -> (\x -> "(fun B => " <> x <> " → B)") <$> typeText a
    TCon (QName "Prim" "Function"), [] -> pure "(fun A B => A → B)"
    TCon (QName "Prim" "Record"), [ row ] -> do
      fields <- closedRow row
      let labels = map fst fields
      need (RecordNode labels)
      applied (recordName labels) <$> traverse (typeText <<< snd) fields
    TCon (QName "Proof" "Law"), [] -> pure "Prop"
    TCon (QName "Proof" name), _ -> throwError ("Proof." <> name <> " can only be used as the result of a theorem")
    TCon name@(QName home short), _
      | Just model <- foreignType name -> applied model <$> traverse typeText args
      | isJust (lookupIn _.classes name env) -> do
          need (ClassNode name)
          applied (className name) <$> traverse typeText args
      | home == "Prim" || isJust (stripPrefix (Pattern "Prim.") home) -> throwError ("the compiler's built-in " <> short <> " isn't supported")
      | otherwise -> do
          need (TypeNode name)
          applied (globalName name) <$> traverse typeText args
    TVar v, _ -> applied (typeVar v) <$> traverse typeText args
    TForAll v inner, [] -> do
      kind <- kindOf v [ inner ]
      inner' <- typeText inner
      pure ("({" <> typeVar v <> " : " <> kind <> "} → " <> inner' <> ")")
    TRowCons _ _ _, _ -> throwError "types that take a row aren't supported"
    TRowEmpty, _ -> throwError "types that take a row aren't supported"
    TOther tag, _ -> throwError ("this kind of type isn't supported (" <> tag <> ")")
    _, _ -> throwError "this type isn't supported"

applied :: String -> Array String -> String
applied f args = if null args then f else "(" <> joinWith " " (f : args) <> ")"

closedRow :: Ty -> M (Array (Tuple String Ty))
closedRow = map (Array.sortWith fst) <<< go
  where
  go = case _ of
    TRowEmpty -> pure []
    TRowCons label t rest -> (Tuple label t : _) <$> go rest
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
  TRowCons _ a r -> arities env seen var a <> arities env seen var r
  _ -> do
    let { head, args } = typeSpine t
    let nested = concatMap (arities env seen var) (filter (_ /= TVar var) args)
    case head of
      TVar v | v == var -> length args : nested
      TCon name | not (elem name seen) -> nested <> concat (zipWith (through name) (paramsOf name) args)
      TForAll _ _ -> arities env seen var head <> nested
      TRowCons _ _ _ -> arities env seen var head <> nested
      _ -> nested
  where
  paramsOf name = case dataDecl env name, classFields env name of
    Just d, _ -> map (\p -> Tuple p (map (normalType env) (concatMap _.args d.ctors))) d.params
    _, Just c -> map (\p -> Tuple p (map snd c.fields)) c.params
    _, _ -> []
  through name (Tuple p bodies) a
    | a == TVar var = concatMap (arities env (snoc seen name) p) bodies
    | otherwise = []

typeBinders :: String -> String -> Array String -> Array Ty -> M String
typeBinders open close vars types = joinWith "" <$> for vars \v -> do
  kind <- kindOf v types
  pure (" " <> open <> typeVar v <> " : " <> kind <> close)

declareType :: QName -> M Unit
declareType name = do
  env <- gets _.env
  let group = typeGroup env name
  types <- for (if null group then [ name ] else Array.sort group) \n -> case dataDecl env n of
    Nothing -> throwError (showQName n <> " isn't exported, so its definition can't be read")
    Just decl -> do
      -- Without this, a type with hidden constructors would look empty, and
      -- anything can be proved about the values of an empty type.
      when (if decl.newtype_ then null decl.ctors else length decl.ctors /= constructorsInCode env n)
        (throwError ("the constructors of " <> showQName n <> " aren't exported, so its definition can't be read"))
      pure { name: n, decl }
  let line n text = { text, loc: Just { path: pathOf env n, pos: noPos, name: n } }
  case types of
    -- Foreign types look like this. So do empty ones, which nothing is lost by
    -- treating the same.
    [ { decl } ] | not decl.newtype_, null decl.ctors -> declareForeignType (line name) name decl
    [ { decl } ] | null group && decl.newtype_ -> do
      params <- typeBinders "(" ")" decl.params (argsOf env decl)
      inner <- traverse typeText (argsOf env decl)
      emit [ line name ("abbrev " <> globalName name <> params <> " := " <> joinWith " " inner) ]
    _ -> do
      -- Lean wants types that are declared together to share their parameters.
      let shared = maybe [] _.decl.params (Array.head types)
      parts <- for types \t -> do
        let rename = substType (Map.fromFoldable (zipWith (\old new -> Tuple old (TVar new)) t.decl.params shared))
        params <- typeBinders "(" ")" shared (map rename (argsOf env t.decl))
        ctors <- for t.decl.ctors \c -> do
          args <- traverse (typeText <<< rename <<< normalType env) c.args
          pure (line t.name ("  | " <> quote c.name <> " : " <> joinWith " → " (snoc args (joinWith " " (globalName t.name : map typeVar shared)))))
        pure { params, lines: line t.name ("inductive " <> globalName t.name <> params <> " where") : ctors }
      case parts of
        [ one ] -> emit one.lines
        _
          | length (Array.nub (map _.params parts)) == 1 -> emit ([ line name "mutual" ] <> concatMap _.lines parts <> [ line name "end" ])
          | otherwise -> throwError ("types that refer to each other must have the same parameters (" <> joinWith ", " (map (showQName <<< _.name) types) <> ")")
      -- Trying every value of an enumeration is cheap, so proofs needn't spell it out.
      for_ types \t -> when (Array.all (null <<< _.args) t.decl.ctors) (emit [ line name ("attribute [grind cases] " <> globalName t.name) ])
  where
  argsOf env decl = map (normalType env) (concatMap _.args decl.ctors)

pathOf :: Env -> QName -> String
pathOf env (QName home _) = maybe "" _.core.path (Map.lookup home env.modules)

constructorsInCode :: Env -> QName -> Int
constructorsInCode env (QName home short) = maybe 0 (length <<< filter isOurs <<< concatMap _.binds <<< _.groups <<< _.core) (Map.lookup home env.modules)
  where
  isOurs b = case b.expr of
    Constructor _ t _ -> t == short
    _ -> false

-- | All that is known about a foreign type is that it isn't empty.
declareForeignType :: (String -> Line) -> QName -> DataDecl -> M Unit
declareForeignType line name decl = do
  kinds <- case decl.kind of
    Nothing -> pure (map (const "Type") decl.params)
    Just k -> traverse kindText (splitArrows k).args
  let
    vars = mapWithIndex (\i _ -> "a" <> show i) kinds
    binders = joinWith "" (zipWith (\v k -> " (" <> v <> " : " <> k <> ")") vars kinds)
    spec = quote' name "$Foreign"
    at f = joinWith " " (f : vars)
  emit
    [ line ("opaque " <> spec <> " : " <> joinWith " → " (snoc (map (\k -> "(" <> k <> ")") kinds) "_root_.NonemptyType.{0}"))
    , line ("def " <> globalName name <> binders <> " : Type := (" <> at spec <> ").type")
    , line ("instance" <> binders <> " : _root_.Nonempty (" <> at (globalName name) <> ") := (" <> at spec <> ").property")
    ]
  where
  quote' (QName home short) suffix = globalName (QName home (short <> suffix))
  kindText k = case k of
    TApp (TApp (TCon (QName "Prim" "Function")) a) b -> (\x y -> "(" <> x <> " → " <> y <> ")") <$> kindText a <*> kindText b
    TCon _ -> pure "Type"
    TVar _ -> pure "Type"
    _ -> throwError ("the kind of " <> showQName name <> " isn't supported")

declareClass :: QName -> M Unit
declareClass name = do
  env <- gets _.env
  case classFields env name of
    Nothing -> throwError ("the class " <> showQName name <> " isn't exported or is built into the compiler")
    Just class_ -> do
      let line text = { text, loc: Just { path: pathOf env name, pos: noPos, name } }
      params <- typeBinders "(" ")" class_.params (map snd class_.fields)
      fields <- for class_.fields \(Tuple label t) -> do
        text <- typeText t
        pure (line ("  " <> quote label <> " : " <> text))
      emit (line ("structure " <> className name <> params <> " where") : fields)

-- Values

declareValue :: QName -> M Unit
declareValue name@(QName home _) = do
  env <- gets _.env
  case Map.lookup name env.groups of
    Nothing -> declareForeign name
    Just group -> do
      let path = pathOf env name
      sigs <- for group.binds \b -> case lookupSig (QName home b.name) env of
        Just sig -> pure { b, sig: sig { type_ = closeRows sig.type_ } }
        Nothing -> throwError ("the type of " <> home <> "." <> b.name <> " can't be read")
      let instances = filter (isJust <<< _.sig.instance_) sigs
      if group.recursive && not (null instances) then do
        for_ sigs \{ b, sig } -> when (isNothing sig.instance_)
          (throwError (home <> "." <> b.name <> " and an instance refer to each other, which isn't supported yet"))
        declareRecursiveInstances home path instances
      else
        declareDefinitions path (map (\{ b, sig } -> { name: QName home b.name, pos: b.pos, type_: sig.type_, expr: readable env b.expr }) sigs)

use :: String -> M Unit
use def = modify_ \s -> s { uses = Set.insert def s.uses }

-- | Declares definitions that may refer to each other.
declareDefinitions :: String -> Array Definition -> M Unit
declareDefinitions path given = elaborateAll given >>= traverse_ (declareCycle path) <<< cycles

-- | Splits definitions into groups that really refer to each other, each after the
-- | ones it uses.
cycles :: Array Definition -> Array (Array Definition)
cycles definitions = go [] (map _.name definitions)
  where
  direct = Map.fromFoldable (map (\d -> Tuple d.name (filter (flip elem (map _.name definitions)) (globals d.expr))) definitions)
  next n = fromMaybe [] (Map.lookup n direct)
  reach = Map.fromFoldable (map (\d -> Tuple d.name (grow (next d.name))) definitions)
  grow names =
    let
      more = Array.nub (names <> concatMap next names)
    in
      if length more == length names then names else grow more
  reaches a b = maybe false (elem b) (Map.lookup a reach)
  go done todo = case Array.find (\n -> Array.all (\m -> reaches m n || not (reaches n m)) todo) todo of
    Nothing -> done
    Just n ->
      let
        group = filter (\m -> m == n || reaches n m && reaches m n) todo
      in
        go (snoc done (filter (\d -> elem d.name group) definitions)) (filter (\m -> not (elem m group)) todo)

declareCycle :: String -> Array Definition -> M Unit
declareCycle path definitions = do
  let
    names = map _.name definitions
    recursive = any (mentions names <<< _.expr) definitions
  parts <- for definitions \d -> declareBind (if recursive then names else []) { path, pos: d.pos, name: d.name } d.type_ d.expr
  let
    together ls = case ls of
      [ one ] -> one
      _ -> [ plain "mutual" ] <> concat ls <> [ plain "end" ]
    own = together (map _.lines parts)
    ends e = map (\l -> l { text = e })
    with choose = together (parts <#> \p -> p.lines <> maybe [] (\e -> ends e (Array.take 1 p.lines)) (choose p.endings))
    guesses = foldl max 0 (map (length <<< _.endings) parts)
    attempts
      | guesses == 0 = []
      -- Lean wants to be told what shrinks in all of them or in none.
      | any (null <<< _.endings) parts = [ with (map _.text <<< Array.find (not <<< _.measured)) ]
      | otherwise = Array.range 0 (guesses - 1) <#> \i -> with \es -> _.text <$> Array.index es (min i (length es - 1))
    lastResort = case traverse _.partial parts of
      Just instances | recursive -> concat instances <> with (const (Just "partial_fixpoint"))
      _ -> []
  emit $ (_ <> concatMap _.equation parts)
    if null attempts && null lastResort then own
    else [ { text: "ps_first", loc: join (_.loc <$> (Array.head =<< _.lines <$> Array.head parts)) } ] <> concat attempts <> own <> [ plain "ps_partial" ] <> lastResort <> [ plain "ps_end" ]

-- | Moves local functions out, and makes the copies of functions over open records
-- | that these definitions need. Local functions that call back into the definitions
-- | join them, and the others are declared when something uses them.
elaborateAll :: Array Definition -> M (Array Definition)
elaborateAll original = do
  let given = map (\d -> d { expr = RecordInstances.named d.expr }) original
  for_ (concatMap (globals <<< _.expr) given) makeRecordInstance
  env <- gets _.env
  results <- for given \d -> case elaborate env d of
    Left reason -> throwError reason
    Right r -> pure { definition: d { expr = r.expr }, lifted: r.lifted, copies: r.copies }
  for_ (concatMap _.copies results) \c -> when (not (Map.member c.name env.made)) do
    let QName _ short = c.name
    group <- case Map.lookup c.of_ env.groups of
      Just { recursive, binds: [ b ] } -> pure { recursive, binds: [ b { name = short } ] }
      _ -> throwError (showQName c.of_ <> " works on open records and is mutually recursive, which isn't supported")
    register [ Tuple c.name c.type_ ] group
  let
    lifted = concatMap _.lifted results
    grow names =
      let
        more = Array.nub (names <> concatMap (map _.name <<< _.definitions) (filter (any (mentions names <<< _.expr) <<< _.definitions) lifted))
      in
        if length more == length names then names else grow more
    joined = grow (map _.name given)
    belongs g = any (\d -> elem d.name joined) g.definitions
  for_ lifted \g ->
    if belongs g then for_ g.definitions \d -> modify_ \s -> s
      { status = Map.insert (ValueNode d.name) InProgress s.status
      , env = s.env { made = Map.insert d.name d.type_ s.env.made }
      }
    else register (map (\d -> Tuple d.name d.type_) g.definitions)
      { recursive: g.recursive, binds: map (\d -> let QName _ short = d.name in { name: short, pos: d.pos, expr: d.expr }) g.definitions }
  modify_ \s -> s { inner = foldl (\m d -> Set.insert (globalName d.name) m) s.inner (concatMap _.definitions lifted) }
  pure (map _.definition results <> concatMap _.definitions (filter belongs lifted))
  where
  register types group = for_ types \(Tuple name t) -> modify_ \s -> s
    { env = s.env { made = Map.insert name t s.env.made, groups = Map.insert name group s.env.groups } }

-- | Declares the instance if it's one for a set of labels.
makeRecordInstance :: QName -> M Unit
makeRecordInstance name@(QName _ short) = do
  env <- gets _.env
  case RecordInstances.made name of
    Just { type_, expr } | not (Map.member name env.made) -> do
      modify_ \s -> s
        { env = s.env
            { made = Map.insert name type_ s.env.made
            , groups = Map.insert name { recursive: false, binds: [ { name: short, pos: noPos, expr } ] } s.env.groups
            }
        }
      for_ (globals expr) makeRecordInstance
    _ -> pure unit

type Ending = { text :: String, measured :: Boolean }

type Declared =
  { lines :: Array Line
  -- | Ways to show that its recursion ends, if Lean may need one.
  , endings :: Array Ending
  -- | What Lean needs to know to define it without showing that it ends.
  , partial :: Maybe (Array Line)
  -- | What it is equal to, when Lean needs to be told.
  , equation :: Array Line
  }

declareBind :: Array QName -> Loc -> Ty -> Expr -> M Declared
declareBind group loc signature expr = do
  outer <- gets _.uses
  let isTheorem = (splitArrows signature).result == TCon theoremName
  sig <- parameters signature expr
  let
    start keyword = keyword <> " " <> globalName loc.name <> sig.binders <> " : "
    guesses = if null group then [] else measures group sig.params sig.body
    shrinks = if null group then pure [] else concat <$> traverse shrinking (helpersOf group sig.params sig.body)
  if isTheorem then do
    let { head, args } = spine sig.body
    case head, args of
      Global _ (QName "Proof" "theorem"), [ law, reason ] -> do
        statement <- expression law
        steps <- proof loc reason
        lemmas <- if null guesses then pure [] else shrinks
        endings <- traverse (ending group lemmas) guesses
        looping <- gets _.looping
        inner <- gets _.inner
        defs <- facts
        let tactic = closeGoal { looping, inner } defs
        pure
          { endings
          , partial: Nothing
          , equation: []
          , lines: { text: start "theorem" <> "ps_any% " <> statement <> " := by", loc: Just loc }
              : map (\s -> { text: "  " <> (if s.closes then s.text <> tactic else s.text), loc: Just loc { pos = s.pos } }) steps
          }
      _, _ -> throwError "a theorem must have a single equation of the form `name args = theorem law reason`"
  else do
    result <- typeText sig.result
    before <- gets _.remember
    modify_ _ { remember = not (null guesses) }
    inner <- expression sig.core
    -- Says what it is before giving it more arguments, which Lean can't always tell.
    core <- if null sig.extra then pure "" else typeText (Array.foldr (fn <<< _.type_) sig.result sig.extra)
    let body = if null sig.extra then inner else "((" <> inner <> " : " <> core <> ") " <> joinWith " " (map (quote <<< _.name) sig.extra) <> ")"
    modify_ _ { remember = before }
    lemmas <- if null guesses then pure [] else shrinks
    endings <- traverse (ending group lemmas) guesses
    some <- if null group then pure Nothing else inhabitant 4 [] sig.result
    -- Lean wants to work out the variables of an instance from its type.
    resultVars <- typeBinders "{" "}" (filter (\v -> String.contains (Pattern (typeVar v)) (result <> fromMaybe "" some)) sig.vars) [ sig.result ]
    use (globalName loc.name)
    when (not (null group) && not (isStructural group sig.params sig.body)) (modify_ \st -> st { looping = Set.insert (globalName loc.name) st.looping })
    -- Lean's automation can't rewrite a match that records what it looked at.
    let
      recorded = not (null guesses) && String.contains (Pattern witness) body
      self = globalName loc.name
      line text = { text, loc: Just loc }
      -- Unfolding only rewrites calls with all their arguments, and `map reverse` or
      -- an instance's members have none.
      bare = not recorded && null group && not (null sig.params) && (not (null sig.extra) || isMember)
      isMember = String.contains (Pattern ".") (shortName loc.name)
      binder p = quote p.name
      whole = "(" <> self <> joinWith "" (map (\v -> " (" <> typeVar v <> " := " <> typeVar v <> ")") sig.vars) <> ")"
      simpler = known loc.name
      equations = case simpler of
        Just k -> k.equations
        Nothing
          | recorded -> [ self <> ".«$plain»" ]
          | bare -> [ self, self <> ".«$bare»" ]
          | otherwise -> []
    when (not (null equations)) (modify_ \st -> st { equations = Map.insert self equations st.equations })
    -- What a simpler equation hides doesn't matter to proofs.
    when (isJust simpler) (modify_ _ { uses = Set.insert self outer })
    pure
      { endings
      , partial: some <#> \v -> [ line ("instance " <> self <> ".«$some»" <> resultVars <> " : _root_.Nonempty " <> result <> " := ⟨" <> v <> "⟩") ]
      , lines: [ { text: start "def" <> result <> " := ps_any% " <> body, loc: Just loc } ]
      , equation:
          case simpler of
            Just k -> map line k.lines
            Nothing
              | recorded ->
                  [ line
                      ( "theorem " <> self <> ".«$plain»" <> sig.binders <> " : " <> joinWith " " (self : map binder sig.params) <> " = "
                          <> forget body
                          <> " := by rw ["
                          <> self
                          <> ".eq_def]; repeat' split; all_goals grind"
                      )
                  ]
              | bare -> [ line ("theorem " <> self <> ".«$bare»" <> sig.types <> " : " <> whole <> " = (fun" <> sig.values <> " => " <> body <> ") := rfl") ]
              | otherwise -> []
      }

-- | The definitions a proof may unfold.
facts :: M (Array String)
facts = gets \s -> withLaws (Array.nub (concatMap (\d -> fromMaybe [ d ] (Map.lookup d s.equations)) (Array.fromFoldable s.uses)))
  where
  withLaws defs = defs <> laws defs

isLooping :: Set String -> String -> Boolean
isLooping looping d = Set.member d looping || maybe false (flip Set.member looping) (String.stripSuffix (Pattern ".«$plain»") d)

witness :: String
witness = "LIT_seen"

forget :: String -> String
forget = Regex.replace (unsafeRegex (witness <> "[0-9]+ : ") Regex.global) ""

-- | What gets smaller, and how to prove it. The lemmas say that some functions
-- | don't return more than they are given.
ending :: Array QName -> Array String -> Measure -> M Ending
ending group lemmas measure = do
  amount <- case measure of
    Down x Nothing _ -> pure (Just (quote x <> ".toUInt32.toNat"))
    Down x (Just bound) extra -> (\b -> Just ("(" <> quote x <> " - " <> b <> plus extra <> ").toUInt32.toNat")) <$> expression bound
    Up x bound extra -> (\b -> Just ("(" <> b <> " - " <> quote x <> plus extra <> ").toUInt32.toNat")) <$> expression bound
    Size x -> pure (Just (quote x <> ".toInt.natAbs"))
    Length x -> pure (Just ("(_root_.List.length " <> quote x <> ")"))
    Total xs -> pure (Just (joinWith " + " (map (\x -> "_root_.SizeOf.sizeOf " <> quote x) xs)))
    Auto -> pure Nothing
  -- The others in the group don't exist yet.
  defs <- filter (\d -> not (any (\n -> isJust (stripPrefix (Pattern (globalName n)) d)) group)) <$> facts
  looping <- gets _.looping
  let
    -- The simplifier could unfold these forever.
    simple = filter (not <<< isLooping looping) defs
    list names = " [" <> joinWith ", " ([ root <> "model.toUInt32_lt", "_root_.List.length_filter_le" ] <> lemmas <> forGrind defs <> names) <> "]"
    known = list (helpers defs)
    -- A lemma about a loop needs its call to stay as it is.
    lemma = case measure of
      _ | null lemmas -> ""
      _ -> "(simp_all +zetaDelta only []; grind [" <> joinWith ", " lemmas <> "]) | grind [" <> joinWith ", " lemmas <> "] | "
  pure
    { measured: isJust amount
    , text: maybe "" (\a -> "termination_by " <> a <> " ") amount
        <> "decreasing_by all_goals (first | decreasing_tactic | "
        <> lemma
        <> "grind"
        <> known
        <> " | exact "
        <> root
        <> "model.step _ _ (by grind"
        <> known
        <> ") (by grind"
        <> known
        <> ") | (simp_all"
        <> " ["
        <> joinWith ", " simple
        <> "]"
        <> "; done) | (simp_all; grind"
        <> known
        <> byCases simple
        <> ") | fail \"fail to show termination\")"
    }
  where
  byCases defs = case measure of
    Length x -> ") | (cases " <> quote x <> " <;> simp_all [" <> joinWith ", " defs <> "]; done) | (cases " <> quote x <> " <;> simp_all [" <> joinWith ", " defs <> "] <;> grind [_root_.List.length_filter_le]"
    _ -> ""
  plus extra = if extra == 0 then "" else " + " <> show extra

-- | Looks for lemmas like `size (filter f xs) <= size xs`, for recursion on what a
-- | function returns. Lean proves them, or they are left out. Returns the lemmas,
-- | and what they and a proof about sizes need.
shrinking :: QName -> M (Array String)
shrinking name = do
  s <- get
  case Map.lookup name s.shrinking of
    Just found -> pure found
    Nothing -> do
      found <- case lookupSig name s.env of
        Just sig | not (isJust (foreignModel name)), Map.member name s.env.groups -> attempt (splitArrows sig.type_)
        _ -> pure []
      modify_ _ { shrinking = Map.insert name found s.shrinking }
      pure found
  where
  attempt { vars, args, result } = do
    env <- gets _.env
    let
      { head } = typeSpine result
      sized = case head of
        TCon n@(QName home _) | home /= "Prim", isNothing (foreignType n), Just decl <- dataDecl env n, not decl.newtype_ ->
          map (\c -> ctorName (QName home c.name) (shortName n) <> ".sizeOf_spec") decl.ctors
        _ -> []
      names = mapWithIndex (\i _ -> "x" <> show i) args
      same = filter (\(Tuple _ t) -> t == result) (zip names args)
    if null sized || null same then pure []
    else do
      types <- typeBinders "{" "}" vars [ Array.foldr fn result args ]
      values <- for (zip names args) \(Tuple x t) -> (\text -> " (" <> x <> " : " <> text <> ")") <$> typeText t
      status <- gets _.status
      equations <- gets _.equations
      let
        uses = case Map.lookup (ValueNode name) status of
          Just (Done defs) -> Array.fromFoldable defs
          _ -> []
        known = concatMap (\d -> fromMaybe [ d ] (Map.lookup d equations)) uses
        call = "(" <> joinWith " " (globalName name : names) <> ")"
        list = " [" <> joinWith ", " (forGrind known <> sized) <> "]"
      lemmas <- for same \(Tuple x _) -> do
        let
          self = globalName name <> ".«$" <> x <> "»"
          others = filter (_ /= x) names
          general = if null others then "" else " generalizing " <> joinWith " " others
        emit
          [ plain "ps_known"
          , plain ("theorem " <> self <> types <> joinWith "" values <> " : _root_.SizeOf.sizeOf " <> call <> " ≤ _root_.SizeOf.sizeOf " <> x <> " := by")
          , plain ("  first | (induction " <> x <> general <> " <;> grind" <> list <> ") | (fun_induction " <> call <> " <;> grind" <> list <> ") | grind" <> list)
          , plain "ps_else"
          , plain ("theorem " <> self <> " : True := trivial")
          , plain "ps_end"
          ]
        pure self
      pure (lemmas <> sized)

-- | A foreign function is taken to be some function of its type, and nothing more
-- | is known about it. That is no assumption at all as long as one exists, so types
-- | that promise too much, like `forall a b. a -> b`, are refused.
declareForeign :: QName -> M Unit
declareForeign name@(QName home short) = do
  env <- gets _.env
  let known = maybe false (elem short <<< _.foreigns <<< _.core) (Map.lookup home env.modules)
  case lookupSig name env of
    Just sig | known -> do
      let t = closeRows sig.type_
      text <- typeText t
      value <- inhabitant 4 [] t
      case value of
        Nothing -> throwError (showQName name <> " is foreign code, and its type promises more than can be taken on trust")
        Just v -> do
          emit [ { text: "opaque " <> globalName name <> " : " <> text <> " := " <> v, loc: Just { path: pathOf env name, pos: noPos, name } } ]
          modify_ \s -> s { assumed = snoc s.assumed name }
    _ -> throwError (showQName name <> " is foreign code, and its type can't be read")

-- | Some value of a type, to show that there is one.
inhabitant :: Int -> Array { term :: String, type_ :: Ty } -> Ty -> M (Maybe String)
inhabitant depth scope t = do
  env <- gets _.env
  let { head, args } = typeSpine t
  case Array.find (\x -> x.type_ == t) scope of
    Just x -> pure (Just x.term)
    Nothing | depth == 0 -> pure Nothing
    Nothing -> case head, args of
      TForAll _ inner, [] -> inhabitant depth scope inner
      TCon (QName "Prim" "Function"), [ a, b ] -> do
        let x = "x" <> show (length scope)
        map (\v -> "(fun " <> x <> " => " <> v <> ")") <$> inhabitant depth (snoc scope { term: x, type_: a }) b
      TCon (QName "Prim" "Record"), [ row ] -> do
        fields <- closedRow row
        values <- for fields \(Tuple label ty) -> map (\v -> quote label <> " := " <> v) <$> inhabitant (depth - 1) scope ty
        text <- typeText t
        pure ((\vs -> "({ " <> joinWith ", " vs <> " } : " <> text <> ")") <$> sequence values)
      TCon name, _
        | Just v <- foreignValue name -> pure (Just v)
        | Just decl <- dataDecl env name ->
            if null decl.ctors then pure (if decl.newtype_ then Nothing else Just "(_root_.Classical.choice inferInstance)")
            else firstOf decl.ctors \c -> do
              let at = substType (Map.fromFoldable (zip decl.params args))
              values <- for c.args (inhabitant (depth - 1) scope <<< at <<< normalType env)
              let QName home _ = name
              pure
                ( sequence values <#> \vs ->
                    if decl.newtype_ && null (typeGroup env name) then joinWith " " vs
                    else applied (ctorName (QName home c.name) (shortName name)) vs
                )
      _, _ -> pure Nothing
  where
  firstOf :: forall a. Array a -> (a -> M (Maybe String)) -> M (Maybe String)
  firstOf xs f = case uncons xs of
    Nothing -> pure Nothing
    Just { head, tail } -> f head >>= case _ of
      Just v -> pure (Just v)
      Nothing -> firstOf tail f

-- | Lean's automation, from the quickest to the most thorough. When none of it
-- | works, the last steps leave the simplified goal behind for the error message.
closeGoal :: { looping :: Set String, inner :: Set String } -> Array String -> String
closeGoal { looping, inner } defs = "first | " <> joinWith " | "
  ([ "ps_same" ] <> withHelpers <> [ grind defs, "decide +kernel" ] <> followLoops <> unfoldLoops <> handlers <> [ "(simp_all" <> list simple <> "; done)", "(simp_all" <> list simple <> "; " <> grind defs <> ")", "simp_all" <> list simple, "skip" ])
  where
  loops = filter (\d -> Set.member d inner) defs
  followLoops =
    if null loops then []
    else [ "((try simp only" <> list simple <> "); ps_loop " <> joinWith " " loops <> " <;> " <> grind defs <> ")" ]
  unfoldLoops =
    if not (any (isLooping looping) defs) then []
    else [ "ps_quietly (simp_all" <> list defs <> "; done)", "ps_quietly (simp_all" <> list defs <> "; ps_same)", "ps_quietly (simp_all" <> list defs <> "; " <> grind defs <> ")" ]
  handlers =
    if not (elem (root <> "model.catchE_catchE") defs) then []
    else [ "(simp_all" <> list (simple <> handling) <> "; done)", "(simp_all" <> list (simple <> handling) <> "; " <> grind (defs <> handling) <> ")" ]
  simple = filter (not <<< isLooping looping) defs
  grind names = "grind" <> list (forGrind names)
  list names = if null names then "" else " [" <> joinWith ", " names <> "]"
  extra = helpers defs
  opaque = filter (\d -> not (elem d (modelsIn (joinWith " " defs)))) defs
  withHelpers = if null extra then [] else [ grind (opaque <> extra) ]

-- | With these, `grind` goes on for minutes when a theorem is false. The simplifier
-- | uses them first.
forGrind :: Array String -> Array String
forGrind = filter (\d -> not (elem d slow))
  where
  slow = map (\law -> root <> "model." <> law) [ "bindE_unit", "bindE_bindE", "catchE_catchE", "handleE_unit", "handleE_handle" ]

-- | Moves leading lambdas into the declaration's binders, where Lean looks for
-- | the argument that a recursion shrinks. A function that is defined without naming
-- | its arguments gets names for them, because Lean only unfolds functions that have
-- | all their arguments.
parameters :: Ty -> Expr -> M { vars :: Array String, types :: String, values :: String, binders :: String, params :: Array Param, extra :: Array Param, result :: Ty, core :: Expr, body :: Expr }
parameters signature expr = do
  let { vars, args, result } = splitArrows signature
  types <- typeBinders "{" "}" vars [ Array.foldr fn result args ]
  let
    go named todo e = case uncons todo, e of
      Just { head, tail }, Abs _ x body -> go (snoc named { name: x, type_: head }) tail body
      _, _ -> { named, todo, core: e }
    found = go [] args expr
    pos = exprPos expr
    extra = mapWithIndex (\i t -> { name: "arg'" <> show i, type_: t }) found.todo
    params = found.named <> extra
    -- `alaF Disj foldMap` coerces `foldMap`, and Lean can't tell that the functors
    -- are functions. Without them it only has to compare the types.
    coercing e = case spine e of
      { head: Global p (QName "Data.Newtype" "alaF"), args: [ _, _, _, _, _, f ] } ->
        applyTo p (Global p (QName "Safe.Coerce" "coerce")) [ Global p (QName "Prim" "undefined"), f ]
      _ -> e
  binders <- for params \p -> (\t -> " (" <> quote p.name <> " : " <> t <> ")") <$> typeText p.type_
  pure
    { vars
    , types
    , values: joinWith "" binders
    , binders: types <> joinWith "" binders
    , params
    , extra
    , result
    , core: if null extra then found.core else coercing found.core
    , body: applyTo pos found.core (map (Local pos <<< _.name) extra)
    }

-- | A recursive instance (`eq` on a list calls `eq` on its tail) becomes one
-- | recursive function per member, because Lean only accepts recursion that shrinks
-- | an argument.
declareRecursiveInstances :: String -> String -> Array { b :: Bind, sig :: Sig } -> M Unit
declareRecursiveInstances home path instances = do
  env <- gets _.env
  let
    unsupported :: forall a r. { name :: String | r } -> M a
    unsupported b = throwError ("the instance " <> home <> "." <> b.name <> " isn't supported")
  parts <- for instances \{ b, sig } -> do
    deps <- maybe (unsupported b) (pure <<< length <<< _.deps) sig.instance_
    let
      { vars, args, result } = splitArrows sig.type_
      { head, args: classArgs } = typeSpine result
    class_ <- case head of
      TCon c | Just decl <- classFields env c, Just { members } <- lookupIn _.classes c env ->
        pure { name: c, params: decl.params, fields: decl.fields, members: map _.name members }
      _ -> unsupported b
    let { params, body } = peel deps (readable env b.expr)
    fields <- case body of
      App _ _ (Global _ _) (Lit _ (RecordLit fs)) -> pure fs
      _ -> unsupported b
    pure { b, sig, vars, deps: args, class_, classArgs, params, fields }
  let
    memberName p m = QName home (p.b.name <> "." <> m)
    lifted = Map.fromFoldable do
      p <- parts
      m <- p.class_.members
      let QName classHome _ = p.class_.name
      pure (Tuple (Tuple (QName classHome m) (QName home p.b.name)) { arity: length p.params, name: memberName p m })

    -- A member may be defined by a function that takes the instance itself, as in
    -- `apply = ap`. Putting that function's body there shows what it really uses.
    unfolded :: Int -> Expr -> Expr
    unfolded fuel e =
      let
        e' = rewriteOnce (open fuel) (relink e)
      in
        if fuel == 0 || e' == e then e' else unfolded (fuel - 1) e'
    isOurs = case _ of
      Global _ n -> any (\p -> QName home p.b.name == n) parts
      _ -> false
    open fuel e = do
      let { head, args } = spine e
      case head of
        Global _ n
          | any (isOurs <<< _.head <<< spine) args
          , not (any (\p -> QName home p.b.name == n) parts)
          , Just { recursive: false, binds: [ b ] } <- Map.lookup n env.groups
          , isNothing (Map.lookup n env.members) -> Just (beta (show fuel) (readable env b.expr) args)
        Accessor _ label d
          | { head: Global _ n, args: given } <- spine d
          , Just p <- Array.find (\q -> QName home q.b.name == n) parts
          , length given == length p.params
          , Just field <- lookup label p.fields -> Just (beta (show fuel) (abstract noPos p.params field) (given <> args))
        _ -> Nothing
    relink = rewrite \e -> do
      let { head, args } = spine e
      case head, uncons args of
        Global pos member, Just { head: dict, tail }
          | { head: Global _ inst, args: dictArgs } <- spine dict
          , Just l <- Map.lookup (Tuple member inst) lifted
          , l.arity == length dictArgs -> Just (applyTo pos (Global pos l.name) (dictArgs <> tail))
        _, _ -> Nothing
  functions <- for parts \p -> for p.class_.members \m -> do
    field <- maybe (unsupported p.b) pure (lookup m p.fields)
    t <- maybe (unsupported p.b) pure (lookup m p.class_.fields)
    let memberType = substType (Map.fromFoldable (zip p.class_.params p.classArgs)) t
    pure
      { name: memberName p m
      , pos: p.b.pos
      , type_: normalType env (foralls p.vars (Array.foldr fn memberType p.deps))
      , expr: abstract (exprPos field) p.params (settle (unfolded 100 field))
      }
  for_ (concat functions) \d -> modify_ \s -> s
    { status = Map.insert (ValueNode d.name) InProgress s.status
    , env = s.env { made = Map.insert d.name d.type_ s.env.made }
    }
  declareDefinitions path (concat functions)
  declareDefinitions path $ parts <#> \p -> do
    let
      pos = p.b.pos
      fields = p.fields <#> \(Tuple label e) -> Tuple label
        if elem label p.class_.members then applyTo pos (Global pos (memberName p label)) (map (Local pos) p.params)
        else relink e
      QName classHome classShort = p.class_.name
      whole = App pos false (Global pos (QName classHome (classShort <> "$Dict"))) (Lit pos (RecordLit fields))
    { name: QName home p.b.name, pos, type_: p.sig.type_, expr: abstract pos p.params whole }

peel :: Int -> Expr -> { params :: Array String, body :: Expr }
peel n = go []
  where
  go params = case _ of
    Abs _ x body | length params < n -> go (snoc params x) body
    body -> { params, body }

-- Expressions

-- | The compiler names instance applications (`eq1 = eq dictEq`) to share them.
-- | Putting them back keeps goals readable.
readable :: Env -> Expr -> Expr
readable env = settle <<< rewrite step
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
        _, _ -> throwError ("the local recursive function " <> joinWith ", " (map _.name g.binds) <> " isn't supported here")
      (\b -> "(" <> joinWith "" binds <> b <> ")") <$> expression body
    Case _ scrutinees alts -> do
      remember <- gets _.remember
      ss <- for (mapWithIndex Tuple scrutinees) \(Tuple i e) -> do
        text <- expression e
        pure if remember then witness <> show i <> " : " <> text else text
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
        -- Reaching for a superclass.
        _ | [ Global _ (QName "Prim" "undefined") ] <- args -> (\f -> applied f [ "()" ]) <$> expression head
        _ -> applied <$> expression head <*> traverse expression args

fieldText :: Tuple String Expr -> M String
fieldText (Tuple label e) = (\x -> quote label <> " := " <> x) <$> expression e

literal :: Literal Expr -> M String
literal = case _ of
  IntLit n -> pure ("(" <> n <> " : _root_.Int32)")
  NumberLit n -> pure (numberLit n)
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

numberLit :: String -> String
numberLit n = "(" <> String.replaceAll (Pattern "+") (String.Replacement "") n <> " : _root_.Float)"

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
  "Prim", "undefined", [] -> pure "(by ps_undefined)"
  "Proof", "equals", [ a, b ] -> (\x y -> "(" <> x <> " = " <> y <> ")") <$> expression a <*> expression b
  "Proof", "holds", [ a ] -> (\x -> "(" <> x <> " = true)") <$> expression a
  "Proof", "implies", [ a, b ] -> (\x y -> "(" <> x <> " → " <> y <> ")") <$> expression a <*> expression b
  -- Calling an uncurried function is calling it.
  "Data.Function.Uncurried", _, _ | isUncurrying -> identically
  "Effect.Uncurried", _, _ | isUncurrying -> identically
  "Proof", _, _ -> throwError ("Proof." <> short <> " can't be used here")
  -- What a line of `do` without an arrow means.
  "Control.Bind", "discard", _
    | Just { head: Global _ (QName "Control.Bind" "discardUnit"), tail } <- uncons args, not (null tail) ->
        globalText env (QName "Control.Bind" "bind") tail
  -- Written out, a recursion that depends on the condition can be seen to end.
  "Control.Applicative", "when", [ dict, condition, action ] | isEffect "applicative" dict -> do
    c <- expression condition
    a <- expression action
    skip <- nothing dict
    pure ("(if " <> c <> " then " <> a <> " else " <> skip <> ")")
  "Control.Applicative", "unless", [ dict, condition, action ] | isEffect "applicative" dict -> do
    c <- expression condition
    a <- expression action
    skip <- nothing dict
    pure ("(if " <> c <> " then " <> skip <> " else " <> a <> ")")
  "Control.Apply", "applySecond", [ dict, a, b ] | isEffect "apply" dict ->
    (\x y -> "(" <> root <> "model.bindE " <> x <> " (fun _ => " <> y <> "))") <$> expression a <*> expression b
  _, _, _
    | Just { head: dict, tail } <- uncons args, Global _ inst <- dict -> do
        rest <- traverse expression tail
        case shortcut' inst rest of
          Just text -> pure text
          Nothing -> ordinary
    | otherwise -> ordinary
  where
  isEffect class_ = case _ of
    Global _ (QName "Effect" i) -> i == class_ <> "Effect"
    Global _ (QName "Effect.Aff" i) -> i == class_ <> "Aff"
    _ -> false
  nothing dict = globalText env (QName "Control.Applicative" "pure") [ dict, Global noPos (QName "Data.Unit" "unit") ]
  isUncurrying = Array.any (\p -> isJust (stripPrefix (Pattern p) short)) [ "runFn", "mkFn", "runEffectFn", "mkEffectFn" ]
  identically = do
    rest <- traverse expression args
    pure case uncons rest of
      Nothing -> "(fun f => f)"
      Just { head, tail } -> applied head tail

  -- The table goes by short names, so make sure they are Prelude's.
  shortcut' inst rest =
    if elem home [ "Data.Eq", "Data.Ord", "Data.Semiring", "Data.Ring", "Data.EuclideanRing", "Data.HeytingAlgebra", "Control.Category", "Control.Semigroupoid", "Data.Functor", "Control.Applicative", "Control.Bind", "Control.Monad.Error.Class", "Effect.Class" ] then shortcut name inst rest
    else Nothing
  ordinary
    | Just model <- foreignModel name = do
        let needs = foreignNeeds name
        for_ needs.records (need <<< RecordNode)
        for_ needs.types (need <<< TypeNode)
        when (length args < needs.skips) (throwError (showQName name <> " can't be used like this"))
        applied model <$> traverse expression (Array.drop needs.skips args)
    | Just class_ <- Map.lookup name env.members = do
        need (ClassNode class_)
        let member = className class_ <> "." <> quote short
        given <- traverse expression args
        pure case uncons given of
          Just { head: dict, tail } -> applied ("(ps_member% " <> member <> " " <> dict <> ")") tail
          Nothing -> member
    | Just class_ <- String.stripSuffix (Pattern "$Dict") short = case args of
        [ Lit _ (RecordLit fields) ] -> do
          need (ClassNode (QName home class_))
          new <- traverse fieldText fields
          pure ("{ " <> joinWith ", " new <> " }")
        _ -> throwError ("the instance of " <> class_ <> " isn't supported")
    | Just type' <- constructorOf env name = do
        need (TypeNode type'.name)
        rest <- traverse expression args
        if type'.transparent then pure case uncons rest of
          Nothing -> "(fun x => x)"
          Just { head, tail } -> applied head tail
        else pure (applied (ctorName name (shortName type'.name)) rest)
    | otherwise = do
        need (ValueNode name)
        applied (globalName name) <$> traverse expression args

-- | When every guard of an alternative fails, matching goes on with the ones after
-- | it. The unguarded ones before it are repeated, though they can't match, because
-- | Lean wants to see all cases covered.
caseOf :: Array String -> Array Alt -> M String
caseOf scrutinees = if null scrutinees then onlyGuards else go []
  where
  onlyGuards alts = case uncons alts of
    Nothing -> pure "MISSING_CASE"
    Just { head: alt, tail } -> chain (guardsOf alt.body) =<< onlyGuards tail

  guardsOf = case _ of
    Plain e -> [ { guard: Nothing, expr: e } ]
    Guarded gs -> map (\g -> { guard: if isTrue g.guard then Nothing else Just g.guard, expr: g.expr }) gs

  go = rematch

  rematch before alts = render <$> walk before alts before

  render { arms, whole } = case whole of
    Just text -> text
    Nothing
      | null arms -> "MISSING_CASE"
      | otherwise -> "(match " <> joinWith ", " scrutinees <> " with " <> joinWith " " arms <> ")"

  walk before alts arms = case uncons alts of
    Nothing -> pure { arms, whole: Nothing }
    Just { head: alt, tail } -> do
      { patterns, tests } <- patternsOf alt.binders
      case alt.body, tests of
        -- It matches anything, so there is nothing to look at yet.
        _, [] | null arms && Array.all (_ == "_") patterns -> do
          whole <- chain (guardsOf alt.body) =<< rematch before tail
          pure { arms, whole: Just whole }
        Plain e, [] -> do
          body <- expression e
          walk (snoc before (arm patterns body)) tail (snoc arms (arm patterns body))
        _, _ -> do
          rest <- rematch before tail
          inner <- chain (guardsOf alt.body) rest
          let body = if null tests then inner else "(if " <> joinWith " ∧ " tests <> " then " <> inner <> " else " <> rest <> ")"
          let arms' = snoc arms (arm patterns body)
          if catchesAll patterns then pure { arms: arms', whole: Nothing } else walk before tail arms'

  chain guards rest = case uncons guards of
    Nothing -> pure rest
    Just { head: { guard: Nothing, expr } } -> expression expr
    Just { head: { guard: Just g, expr }, tail } -> do
      test <- expression g
      yes <- expression expr
      no <- chain tail rest
      pure ("(if " <> test <> " then " <> yes <> " else " <> no <> ")")

  -- Nothing after a row of plain variables is reachable in Lean's match.
  catchesAll = Array.all (\p -> String.contains (Pattern "LIT") p && not (String.contains (Pattern " ") p) || p == "_")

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
    -- Unlike `=`, this says that 0.0 and -0.0 are the same, as JavaScript does.
    NumberLit n -> pure { text: fresh, tests: [ "(" <> fresh <> " == " <> numberLit n <> ") = true" ] }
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
      Just { transparent: true }, [ p ] -> p
      _, _ -> { text: "(" <> joinWith " " (ctorName ctor typeName : map _.text ps) <> ")", tests }
  where
  nested bs = traverse (\(Tuple i b) -> pattern (fresh <> "_" <> show i) b) (mapWithIndex Tuple bs)

-- Proofs

mentionsLocal :: String -> Alt -> Boolean
mentionsLocal x alt = elem x case alt.body of
  Plain e -> freeLocals e
  Guarded gs -> concatMap (\g -> freeLocals g.guard <> freeLocals g.expr) gs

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
          -- Says what the variable is, when the proof goes on to use it by name.
          pure case s of
            Local _ x | not (any (mentionsLocal x) alts) -> text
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
        { head: Global _ (QName "Proof" "by"), args: [ Lit _ (ArrayLit used) ] } -> do
          named <- for (mapWithIndex Tuple used) \(Tuple i fact) -> do
            text <- expression fact
            pure { text: indent <> "have used" <> show (i + 1) <> " := " <> text, pos: exprPos fact, closes: false }
          pure (snoc named { text: indent, pos, closes: true })
        _ -> throwError ("the proof of " <> showQName loc.name <> " must be built from `case`, `qed` and `by [...]`")
