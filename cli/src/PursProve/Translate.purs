-- | Turns theorems, and the code they mention, into Lean.
-- |
-- | Only what a theorem reaches is translated. Anything that can't be translated
-- | faithfully fails the theorems that depend on it, and never becomes an assumption.
module PursProve.Translate (Line, Loc, Output, theoremsIn, translate) where

import Prelude

import Control.Monad.Except (ExceptT, catchError, runExceptT, throwError)
import Control.Monad.State (State, runState)
import Control.Monad.State.Class (gets, modify_)
import Control.Monad.Writer (runWriter)
import Data.Array (all, any, concat, concatMap, filter, foldl, foldr, length, mapMaybe, mapWithIndex, null, snoc, uncons, zip, zipWith, (:))
import Data.Array as Array
import Data.Either (Either(..), either)
import Data.Array.NonEmpty as NonEmpty
import Data.Foldable (for_, lookup, traverse_)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, isNothing, maybe)
import Data.Set as Set
import Data.String (Pattern(..), contains, joinWith)
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..), fst)
import PursProve.CoreFn (Expr(..), Group, Literal(..), Module, Pos, QName(..), abstract, apply', beta, global, globals, noPos, rewrite, showQName, spine)
import PursProve.Docs (Docs, Ty(..))
import PursProve.Elaborate (Definition, closeRows, elaborate)
import PursProve.Env (Env, Loaded, classFields, closure, dataDecl, fn, foralls, instanceDecl, isModel, isTransparent, mkEnv, normalType, splitArrows, splitForalls, substType, typeGroup, typeNames, typeOf, typeSpine)
import PursProve.Measure (Measure(..), Param, isStructural, measures)
import PursProve.RecordInstances as RecordInstances
import PursProve.Tidy (tidy)
import PursProve.Write (Node(..), W, applied, binder, braces, className, explicit, expression, globalName, implicit, kindOf, paramKinds, proof, quote, recordName, typeText, typeVar)

-- | Where a line of Lean came from, to report its errors there.
type Loc = { path :: String, pos :: Pos, name :: QName }

type Line = { text :: String, loc :: Loc }

type Output =
  { lines :: Array Line
  , rejected :: Array { loc :: Loc, message :: String }
  -- | Foreign functions that theorems rely on, but nothing is known about.
  , assumed :: Array QName
  }

type St =
  { env :: Env
  -- | What was declared, or why it couldn't be.
  , seen :: Map Node (Either String Unit)
  , lines :: Array Line
  , assumed :: Array QName
  }

type M = ExceptT String (State St)

-- | Every theorem in a module. The compiler gives a warning for one without a type, and
-- | nothing says what those are, so they are found by what they are made of.
theoremsIn :: { core :: Module, docs :: Docs } -> Array Loc
theoremsIn { core, docs } =
  if core.name == "Proof" then []
  else concatMap _.binds core.groups # mapMaybe \b ->
    if maybe (isTheorem b.expr) endsInTheorem (Map.lookup b.name docs.values) then Just { path: core.path, pos: b.pos, name: QName core.name b.name } else Nothing
  where
  endsInTheorem = case _ of
    TForAll _ t -> endsInTheorem t
    TConstrained _ t -> endsInTheorem t
    t -> (splitArrows t).result == theoremType
  isTheorem = case _ of
    Abs _ e -> isTheorem e
    Let _ e -> isTheorem e
    e -> case (spine e).head of
      Global _ name -> name == QName "Proof" "theorem"
      _ -> false

theoremType :: Ty
theoremType = TCon (QName "Proof" "Theorem")

translate :: Set.Set String -> Loaded -> Array Loc -> Output
translate models modules theorems =
  { lines: final.lines
  , assumed: final.assumed
  , rejected: mapMaybe (\(Tuple loc result) -> either (\message -> Just { loc, message }) (const Nothing) result) (zip theorems results)
  }
  where
  Tuple results final = runState (traverse (\t -> runExceptT (need (ValueNode t.name))) theorems)
    { env: mkEnv models modules, seen: Map.empty, lines: [], assumed: [] }

emit :: Array Line -> M Unit
emit new = modify_ \s -> s { lines = s.lines <> new }

-- | Declares something before it is used.
need :: Node -> M Unit
need node = do
  { env, seen } <- gets identity
  case Map.lookup node seen of
    Just result -> either throwError pure result
    Nothing -> unless (isModelled env) do
      -- Finding it again inside itself is fine.
      mark env (Right unit)
      catchError (declare node) \reason -> mark env (Left reason) *> throwError reason
  where
  isModelled env = case node of
    TypeNode name -> isModel name env
    ValueNode name -> isModel name env
    RecordNode labels -> Set.member (braces labels) env.models
    ClassNode _ -> false
  mark env result = modify_ \s -> s { seen = foldl (\m n -> Map.insert n result m) s.seen (together env) }
  -- What refers to each other is declared as one.
  together env = case node of
    ValueNode name@(QName home _) | Just group <- Map.lookup name env.groups -> map (\b -> ValueNode (QName home b.name)) group.binds
    TypeNode name -> map TypeNode (typeGroup env name)
    _ -> [ node ]

-- | Declares what some Lean text needs, and returns the text.
written :: forall a. W a -> M a
written writer = do
  let Tuple result nodes = runWriter (runExceptT writer)
  traverse_ need nodes
  either throwError pure result

declare :: Node -> M Unit
declare node = gets _.env >>= \env -> case node of
  TypeNode name -> declareTypes env (typeGroup env name)
  ClassNode name -> for_ (classFields env name) \class_ -> do
    fields <- for class_.fields \(Tuple label t) -> (\text -> "  " <> quote label <> " : " <> text) <$> written (typeText env t)
    emitAt env name (("structure " <> className name <> parameters class_.params (paramKinds class_) <> " where") : fields)
  RecordNode labels -> do
    let params = mapWithIndex (\i _ -> "T" <> show i) labels
    emitAt env (QName "" (braces labels))
      ( [ "@[ext, grind ext] structure " <> recordName labels <> joinWith "" (map (\p -> binder explicit p "Type") params) <> " where" ]
          <> zipWith (\label p -> "  " <> quote label <> " : " <> p) labels params
          <> [ "ps_nonempty " <> recordName labels ]
      )
  ValueNode name -> case Map.lookup name env.groups of
    Just group -> declareGroup env name group
    Nothing -> declareForeign env name

parameters :: Array String -> Array String -> String
parameters names kinds = joinWith "" (zipWith (binder explicit <<< typeVar) names kinds)

locOf :: Env -> QName -> Loc
locOf env name@(QName home _) = { path: maybe "" _.core.path (Map.lookup home env.modules), pos: noPos, name }

emitAt :: Env -> QName -> Array String -> M Unit
emitAt env name = emit <<< map { text: _, loc: locOf env name }

declareTypes :: Env -> Array QName -> M Unit
declareTypes env group = do
  types <- for group \name -> maybe (throwError (showQName name <> " isn't known")) (\decl -> pure { name, decl }) (dataDecl env name)
  case types of
    [ { name, decl } ] | not decl.newtype_, null decl.ctors -> do
      -- Foreign types look like this. So do empty ones, which nothing is lost by treating
      -- the same: all that is known is that there is some value.
      let kinds = paramKinds decl
      let vars = mapWithIndex (\i _ -> "T" <> show i) kinds
      let secret = applied (globalName (hidden name)) vars
      let binders = joinWith "" (zipWith (binder explicit) vars kinds)
      emitAt env name
        [ "opaque " <> globalName (hidden name) <> " : " <> joinWith " → " (snoc kinds "_root_.NonemptyType.{0}")
        , "def " <> globalName name <> binders <> " : Type := " <> secret <> ".type"
        , "instance" <> binders <> " : _root_.Nonempty " <> applied (globalName name) vars <> " := " <> secret <> ".property"
        ]
    [ { name, decl } ] | isTransparent env name -> do
      inner <- for (concatMap _.args decl.ctors) (written <<< typeText env <<< normalType env)
      emitAt env name [ "abbrev " <> globalName name <> parameters decl.params (paramKinds decl) <> " := " <> joinWith "" inner ]
    _ -> do
      let groupSet = Set.fromFoldable group
      when (any (\{ decl } -> any (\c -> any (reachesUnderFn env groupSet <<< normalType env) c.args) decl.ctors) types)
        (throwError "a recursive type that contains itself inside a function isn't supported, because it can be used to loop forever")
      lines <- for types \{ name, decl } -> do
        -- Lean wants types that are declared together to share their parameters.
        let shared = mapWithIndex (\i _ -> "t" <> show i) decl.params
        let rename = substType (Map.fromFoldable (zipWith (\old new -> Tuple old (TVar new)) decl.params shared)) <<< normalType env
        ctors <- for decl.ctors \c -> do
          args <- traverse (written <<< typeText env <<< rename) c.args
          pure ("  | " <> quote c.name <> " : " <> joinWith " → " (snoc args (applied (globalName name) (map typeVar shared))))
        pure (map { text: _, loc: locOf env name } (("inductive " <> globalName name <> parameters shared (paramKinds decl) <> " where") : ctors))
      emit (mutually lines)
      for_ types \{ name, decl } -> emitAt env name
        -- Trying every value of an enumeration is cheap, so proofs needn't spell it out.
        ([ "ps_nonempty " <> globalName name ] <> if all (null <<< _.args) decl.ctors then [ "attribute [grind cases] " <> globalName name ] else [])
  where
  hidden (QName home name) = QName home (name <> "$Foreign")

-- | Whether a constructor argument mentions any type in `group` inside a function,
-- | including through another data type or newtype. In strict PureScript such a type can
-- | be inhabited by a circular thunk, so Lean can't treat it as well-founded.
reachesUnderFn :: Env -> Set.Set QName -> Ty -> Boolean
reachesUnderFn env groupSet = go Set.empty false
  where
  go visited underFn t = case t of
    TForAll _ inner -> go visited underFn inner
    TConstrained c inner -> any (go visited true) c.args || go visited true inner
    TRowCons _ field rest -> go visited underFn field || go visited underFn rest
    _ -> case typeSpine t of
      { head: TCon (QName "Prim" "Function"), args } -> any (go visited true) args
      { head: TCon name, args }
        | name == QName "Effect" "Effect" || name == QName "Effect.Aff" "Aff" -> any (go visited true) args
        | underFn && Set.member name groupSet -> true
        | not (Set.member name groupSet)
        , not (Set.member name visited)
        , Just decl <- dataDecl env name
        , not (null decl.ctors)
        , length args >= length decl.params
        , any (\a -> any (\n -> Set.member n groupSet) (typeNames a)) args ->
            let
              subst = Map.fromFoldable (zip decl.params args)
              restArgs = Array.drop (length decl.params) args
              body = any (\c -> any (\arg -> go (Set.insert name visited) underFn (normalType env (substType subst arg))) c.args) decl.ctors
            in
              body || any (go visited underFn) restArgs
        | otherwise -> any (go visited underFn) args
      { head, args } -> (if head == t then false else go visited underFn head) || any (go visited underFn) args

-- | Wraps declarations that refer to each other.
mutually :: Array (Array Line) -> Array Line
mutually declarations = case declarations, Array.head (concat declarations) of
  [ one ], _ -> one
  _, Nothing -> []
  _, Just line -> [ line { text = "mutual" } ] <> concat declarations <> [ line { text = "end" } ]

-- | A foreign function is taken to be some function of its type, and nothing more
-- | is known about it. That is no assumption at all as long as one exists, so Lean refuses
-- | types that promise too much, like `forall a b. a -> b`.
declareForeign :: Env -> QName -> M Unit
declareForeign env name = do
  t <- maybe (throwError ("the type of " <> showQName name <> " isn't known")) pure (typeOf name env)
  text <- written (typeText env (closeRows t))
  emitAt env name [ "opaque " <> globalName name <> " : " <> text <> " := by ps_some" ]
  modify_ \s -> s { assumed = snoc s.assumed name }

-- Definitions

declareGroup :: Env -> QName -> Group -> M Unit
declareGroup env name@(QName home _) group = do
  definitions <- for group.binds \b -> do
    let own = QName home b.name
    t <- maybe (throwError ("the type of " <> showQName own <> " isn't known")) pure (typeOf own env)
    pure { name: own, pos: b.pos, type_: closeRows t, expr: tidy env b.expr }
  let instances = filter (\d -> isJust (instanceDecl d.name env)) definitions
  if group.recursive && not (null instances) then do
    { functions, dictionaries } <- either throwError pure (membersOf env instances)
    declareDefinitions path (filter (\d -> not (isModel d.name env)) functions <> dictionaries <> filter (\d -> isNothing (instanceDecl d.name env)) definitions)
  else declareDefinitions path definitions
  where
  path = (locOf env name).path

-- | Declares definitions that may refer to each other, each after the ones it uses.
declareDefinitions :: String -> Array Definition -> M Unit
declareDefinitions path given = do
  definitions <- concat <$> traverse elaborated given
  let
    names = Set.fromFoldable (map _.name definitions)
    direct = Map.fromFoldable (map (\d -> Tuple d.name (Set.intersection names (Set.fromFoldable (globals d.expr)))) definitions)
    next n = fromMaybe Set.empty (Map.lookup n direct)
    reach d = closure next (next d.name)
    -- What a definition uses reaches less than it does, unless they use each other.
    order d = let all' = Set.insert d.name (reach d) in Tuple (Set.size all') all'
  for_ (map NonEmpty.toArray (Array.groupAllBy (\a b -> compare (order a) (order b)) definitions)) \cycle ->
    declareCycle path (any (\d -> Set.member d.name (reach d)) cycle) cycle

-- | Moves local functions out, and makes the copies of functions over open records and the
-- | instances for records that a definition needs.
elaborated :: Definition -> M (Array Definition)
elaborated d = do
  for_ (globals d.expr) recordInstance
  env <- gets _.env
  { definitions, copies } <- either throwError pure (elaborate env d)
  for_ copies \c -> case Map.lookup c.of_ env.groups of
    Just { recursive, binds: [ b ] } -> register c.name c.type_ recursive b
    _ -> throwError (showQName c.of_ <> " works on open records and is mutually recursive, which isn't supported")
  for_ definitions \{ name, type_ } -> modify_ \s -> s { env = if isJust (typeOf name s.env) then s.env else s.env { made = Map.insert name type_ s.env.made }, seen = Map.insert (ValueNode name) (Right unit) s.seen }
  pure definitions
  where
  register name@(QName _ short) type_ recursive bind = modify_ \s -> s
    { env = s.env { made = Map.insert name type_ s.env.made, groups = Map.insert name { recursive, binds: [ bind { name = short } ] } s.env.groups } }
  recordInstance name = gets _.env >>= \env -> for_ (RecordInstances.made name) \{ type_, expr } ->
    unless (Map.member name env.made) do
      register name type_ false { name: "", pos: noPos, dictionary: false, expr }
      for_ (globals expr) recordInstance

-- | A definition, with its arguments apart from its body. The extra ones are those it
-- | doesn't name. They get names because Lean only writes out a function that has all its
-- | arguments, and sees a recursion end by what is in them.
type Shape = { definition :: Definition, vars :: Array String, type_ :: Ty, params :: Array Param, extra :: Array Param, result :: Ty, core :: Expr, body :: Expr }

shapeOf :: Definition -> Shape
shapeOf definition = go [] args definition.expr
  where
  { vars, body: type_ } = splitForalls definition.type_
  { args, result } = splitArrows type_
  go named todo e = case uncons todo, e of
    Just { head, tail }, Abs x body -> go (snoc named { name: x, type_: head }) tail body
    _, _ ->
      let
        extra = mapWithIndex (\i t -> { name: "arg'" <> show i, type_: t }) todo
      in
        { definition, vars, type_, params: named <> extra, extra, result, core: e, body: apply' e (map (Local <<< _.name) extra) }

-- | Declares definitions that all refer to each other, or one that doesn't.
declareCycle :: String -> Boolean -> Array Definition -> M Unit
declareCycle path recursive definitions = do
  env <- gets _.env
  let
    group = if recursive then map _.name definitions else []
    shapes = map shapeOf definitions
    structural = all (\s -> isStructural group s.params s.body) shapes
    guesses = if structural then [] else map (\s -> measures group s.params s.body) shapes
  parts <- traverse (declareOne { env, path, recursive, structural }) shapes
  endings <- traverse (traverse (written <<< ending env)) guesses
  let
    ended texts = mutually (zipWith (\lines text -> lines <> map (\line -> line { text = text }) (Array.take 1 lines)) (map _.lines parts) texts)
    guessed = mapWithIndex (\i _ -> ended (mapMaybe (\es -> Array.index es (min i (length es - 1))) endings)) (fromMaybe [] (Array.last (Array.sortWith length endings)))
    -- Lean only allows this where it can't lead to a contradiction.
    partial = if any _.isTheorem parts then [] else [ ended (map (const "partial_fixpoint") parts) <> each "run_cmd Lean.logInfo \"ps_partial\"" ]
    note text = concatMap (map (_ { text = text }) <<< Array.take 1 <<< _.lines) (Array.take 1 parts)
    each text = concatMap (map (_ { text = text }) <<< Array.take 1 <<< _.lines) parts
    own = mutually (map _.lines parts)
  emit
    if recursive then note "ps_first" <> concatMap (note "ps_or" <> _) (guessed <> [ own ] <> partial) <> note "ps_end"
    else own
  emit (concatMap _.after parts)

type Declared = { isTheorem :: Boolean, lines :: Array Line, after :: Array Line }

declareOne :: { env :: Env, path :: String, recursive :: Boolean, structural :: Boolean } -> Shape -> M Declared
declareOne { env, path, recursive, structural } { definition: { name, pos }, vars, type_, params, extra, result, core, body } = do
  values <- joinWith "" <$> for params \p -> binder explicit (quote p.name) <$> written (typeText env p.type_)
  let start keyword = keyword <> " " <> self <> types <> values <> " : "
  if result == theoremType then case spine body of
    { head: Global _ (QName "Proof" "theorem"), args: [ law, reason ] } -> do
      statement <- written (expression { env, remember: false } law)
      steps <- written (proof env reason)
      pure
        { isTheorem: true
        , lines: line (start "theorem" <> "ps_any% " <> statement <> " := by") : map (\s -> { text: s.text, loc: loc { pos = s.pos } }) steps
        , after: []
        }
    _ -> throwError "a theorem must have a single equation of the form `name args = theorem law reason`"
  else do
    resultText <- written (typeText env result)
    -- Says what it is before giving it more arguments, which Lean can't always tell.
    coreType <- written (typeText env (foldr (fn <<< _.type_) result extra))
    let
      bodyText remember = written (expression { env, remember } core) <#> \text ->
        if null extra then text else "((" <> text <> " : " <> coreType <> ") " <> joinWith " " (map (quote <<< _.name) extra) <> ")"
      equation short statement by = [ line ("theorem " <> self <> "." <> quote short <> statement <> " := " <> by) ]
      -- The simplifier could write out a loop forever.
      attribute short = [ line ("attribute [" <> (if structural then "simp, " else "") <> "grind =] " <> self <> short) ]
    text <- bodyText (not structural)
    plain <- bodyText false
    pure
      { isTheorem: false
      , lines: [ line (start (if inlined then "@[inline] def" else "def") <> resultText <> " := ps_any% " <> text) ]
      , after:
          if inlined then []
          -- Lean can't rewrite a match that records what it looked at.
          else if text /= plain then
            equation "$plain" (types <> values <> " : ps_any% (" <> applied self (map (quote <<< _.name) params) <> " = " <> plain <> ")") ("by rw [" <> self <> ".eq_def]; ps_plain")
              <> attribute ".«$plain»"
          else attribute ""
            -- Those only write out calls with all their arguments, which `map reverse` isn't.
            <>
              if recursive || null extra then []
              else
                equation "$bare" (types <> " : ps_any% (@" <> self <> joinWith "" (map (append " " <<< typeVar) vars) <> " = (fun" <> values <> " => " <> plain <> "))") "rfl" <> attribute ".«$bare»"
      }
  where
  self = globalName name
  loc = { path, pos, name }
  line text = { text, loc }
  types = joinWith "" (map (\v -> binder implicit (typeVar v) (kindOf env [ type_ ] v)) vars)
  -- Local functions and an instance's members are written out wherever they are used.
  inlined = not recursive && let QName _ short = name in contains (Pattern ".") short

-- | How to show that a recursion ends.
ending :: Env -> Measure -> W String
ending env measure = (_ <> "decreasing_by ps_ends") <$> case measure of
  Distance from to plus -> (\a b -> "termination_by (" <> b <> " - " <> a <> " + " <> show plus <> ").toUInt32.toNat ") <$> bound from <*> bound to
  Size x -> pure ("termination_by " <> quote x <> ".toInt.natAbs ")
  Length x -> pure ("termination_by " <> quote x <> ".length ")
  Total xs -> pure ("termination_by " <> joinWith " + " (map (\x -> "_root_.SizeOf.sizeOf " <> quote x) xs) <> " ")
  Auto -> pure ""
  where
  bound = expression { env, remember: false }

-- Instances

type Instance = { definition :: Definition, vars :: Array String, deps :: Array Ty, class_ :: QName, substitution :: Map String Ty, params :: Array String, fields :: Array (Tuple String Expr) }

-- | A recursive instance (`eq` on a list calls `eq` on its tail) becomes one recursive
-- | function per member, because Lean only accepts recursion that shrinks an argument.
membersOf :: Env -> Array Definition -> Either String { functions :: Array Definition, dictionaries :: Array Definition }
membersOf env definitions = do
  instances <- for definitions \d -> maybe (Left ("the instance " <> showQName d.name <> " isn't supported")) Right (instanceOf d)
  let
    ours e = case spine e of
      { head: Global _ name, args } | Just i <- Array.find (\other -> other.definition.name == name) instances, length args == length i.params -> Just { i, args }
      _ -> Nothing
    -- Calls a member's function instead of the member.
    relink = rewrite case _ of
      App (Global pos member) dict | Map.member member env.members, Just { i, args } <- ours dict -> apply' (Global pos (memberName i (short member))) args
      e -> e

    -- A member may be defined by a function that takes the instance itself, as in
    -- `apply = ap`. Putting that function's body there shows what it really uses.
    unfolded :: Int -> Expr -> Expr
    unfolded fuel e = let e' = rewrite open (relink e) in if fuel == 0 || e' == e then e' else unfolded (fuel - 1) e'
    open e = case spine e of
      { head: f@(Abs _ _), args } | not (null args) -> beta f args
      { head: Global _ name, args }
        | any (isJust <<< ours) args, not (Map.member name env.members), Just { recursive: false, binds: [ b ] } <- Map.lookup name env.groups -> beta (tidy env b.expr) args
      { head: Accessor label dict, args: [] } | Just { i, args } <- ours dict, Just field <- lookup label i.fields -> beta (abstract i.params field) args
      _ -> e
    isMember i label = let QName home _ = i.class_ in Map.member (QName home label) env.members
    functions = do
      i <- instances
      Tuple label field <- filter (isMember i <<< fst) i.fields
      t <- maybe [] (Array.fromFoldable <<< lookup label <<< _.fields) (classFields env i.class_)
      pure i.definition
        { name = memberName i label
        , type_ = normalType env (foralls i.vars (foldr fn (substType i.substitution t) i.deps))
        , expr = abstract i.params (tidy env (unfolded 100 field))
        }
    dictionaries = instances <#> \i ->
      let
        field (Tuple label e) = Tuple label if isMember i label then apply' (global' (memberName i label)) (map Local i.params) else relink e
        QName home name = i.class_
      in
        i.definition { expr = abstract i.params (App (global home (name <> "$Dict")) (Lit (RecordLit (map field i.fields)))) }
  pure { functions, dictionaries }
  where
  short (QName _ name) = name
  global' = Global noPos
  memberName i label = let QName home name = i.definition.name in QName home (name <> "." <> label)
  instanceOf definition = do
    { deps: given } <- instanceDecl definition.name env
    let { vars, body } = splitForalls definition.type_
    let { args: deps, result } = splitArrows body
    let { params, core } = peel (length given) definition.expr
    class_ <- case (typeSpine result).head of
      TCon class_ -> Just class_
      _ -> Nothing
    decl <- classFields env class_
    case core of
      App (Global _ _) (Lit (RecordLit fields)) -> Just { definition, vars, deps, class_, substitution: Map.fromFoldable (zip decl.params (typeSpine result).args), params, fields }
      _ -> Nothing
  peel n e = case e of
    Abs x body | n > 0 -> let rest = peel (n - 1) body in rest { params = x : rest.params }
    _ -> { params: [], core: e }
