module PursProve.Main (Options, defaults, main, openSource, parseArgs) where

import Prelude

import Control.Parallel (parallel, sequential)
import Data.Argonaut.Encode (encodeJson)
import Foreign.Object as Object
import Data.Argonaut.Core (Json, stringify)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, printJsonDecodeError)
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Array (concatMap, drop, elem, filter, foldl, mapMaybe, null, snoc)
import Data.Array as Array
import Data.Bifunctor (lmap)
import Data.Either (Either(..), either)
import Data.Foldable (and, fold, for_)
import Data.Int as Int
import Data.List (List(..), fromFoldable, (:))
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, isNothing, maybe)
import Data.Monoid (power)
import Data.Set as Set
import Data.String (Pattern(..), contains, joinWith, split, stripPrefix, stripSuffix)
import Data.String.CodeUnits as CU
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, Milliseconds(..), bracket, delay, runAff_)
import Effect.Class (liftEffect)
import Effect.Class.Console (log)
import Effect.Console as Console
import Effect.Exception (message, throw)
import Node.Encoding (Encoding(..))
import Node.FS.Perms (all, mkPerms)
import Node.FS.Sync (exists, mkdir', readTextFile, unlink, writeTextFile)
import Node.Process as Process
import PursProve.Check (render)
import PursProve.CoreFn (decodeModule, showQName)
import PursProve.Docs (decodeDocs, openPrefix)
import PursProve.Env (Loaded, closure, mkEnv)
import PursProve.Explore (Kind(..), Settings, Limits, Verdict(..), checksIn, explore, kindName)
import PursProve.Lean (prove)
import PursProve.Run (acquire, cliFolder, compilation, configure, fail, joinPath, run, stats)
import PursProve.Translate (theoremsIn)

type Options =
  { output :: String
  , package :: Maybe String
  , modules :: Array String
  , backend :: Maybe (Array String)
  , limits :: Limits
  , settings :: Settings
  , json :: Boolean
  , list :: Boolean
  , target :: Maybe String
  , failSampled :: Boolean
  , failAssumed :: Boolean
  , failPartial :: Boolean
  , allow :: Array String
  }

usage :: String
usage =
  """Usage: purs-prove [options] [MODULE...]

Compiles the project, proves every theorem in it, and runs every check of a
concurrent program or a state machine, or only those in the given modules.
Exits with 1 if any of them fails.

  -p NAME        The spago package to build
  --output DIR   Where compiled modules go (default: .purs-prove/output)
  --orders N     How many orders to try for each check (default: 100000)
  --states N     How many states to try for each check (default: 1000000)
  --samples N    If that isn't all of them, also try N runs at random, and don't
                 fail if nothing is wrong with those
  --seed N       Start from another number for other random runs (default: 1)
  --list         Inventory only
  --check NAME   Select one fully qualified declaration
  --json         Print machine-readable results and timings
  --jobs N       Maximum simultaneous Lean processes or workers
  --timeout MS   Wall-clock limit per check worker (0 disables)
  --no-skip      Explore without schedule reduction
  --replay PATH  Replay one schedule with --check (start or comma-separated indices)
  --fail-on-sampled, --fail-on-assumptions, --fail-on-partial
                 Reject these results in CI (--strict enables all three)
  --allow NAME   Allow one foreign or partial dependency under those policies
  --backend-es   Run checks on what `purs-backend-es` makes of the project
  --int-tags, --directives FILE
                 The same, and tells it this
  --help         Show this text
  --version      Show the version"""

defaults :: Options
defaults =
  { output: ".purs-prove/output"
  , package: Nothing
  , modules: []
  , backend: Nothing
  , limits: { orders: 100000, states: 1000000, samples: 0, seed: 1 }
  , settings: { jobs: 0, timeout: 0, skip: true, replay: Nothing }
  , list: false
  , json: false
  , target: Nothing
  , failSampled: false
  , failAssumed: false
  , failPartial: false
  , allow: []
  }

main :: Effect Unit
main = do
  args <- drop 2 <$> Process.argv
  if elem "--help" args then log usage
  else if elem "--version" args then log =<< version
  else runAff_ (finish (elem "--json" args)) (maybe (fail usage) check (parseArgs args))
  where
  finish json = case _ of
    Left e -> do
      when json (log (stringify (encodeJson { success: false, reason: "execution-error", text: message e })))
      Console.error (message e)
      Process.exit' 2
    Right ok -> unless ok (Process.exit' 1)

version :: Effect String
version = do
  text <- readTextFile UTF8 (joinPath [ cliFolder, "..", "package.json" ])
  pure case (decodeJson =<< parseJson text) :: Either JsonDecodeError { version :: String } of
    Right v -> v.version
    Left _ -> "unknown"

parseArgs :: Array String -> Maybe Options
parseArgs = parse defaults <<< fromFoldable

parse :: Options -> List String -> Maybe Options
parse options = case _ of
  Nil -> Just options
  "-p" : name : rest -> parse options { package = Just name } rest
  "--output" : folder : rest -> parse options { output = folder } rest
  "--orders" : n : rest | Just orders <- nonNegative n -> parse options { limits { orders = orders } } rest
  "--states" : n : rest | Just states <- nonNegative n -> parse options { limits { states = states } } rest
  "--samples" : n : rest | Just samples <- nonNegative n -> parse options { limits { samples = samples } } rest
  "--seed" : n : rest | Just seed <- Int.fromString n -> parse options { limits { seed = seed } } rest
  "--list" : rest -> parse options { list = true } rest
  "--json" : rest -> parse options { json = true } rest
  "--check" : name : rest -> parse options { target = Just name } rest
  "--jobs" : n : rest | Just jobs <- nonNegative n, jobs > 0 -> parse options { settings { jobs = jobs } } rest
  "--timeout" : n : rest | Just timeout <- nonNegative n -> parse options { settings { timeout = timeout } } rest
  "--no-skip" : rest -> parse options { settings { skip = false } } rest
  "--replay" : path : rest -> parse options { settings { replay = Just path } } rest
  "--strict" : rest -> parse options { failSampled = true, failAssumed = true, failPartial = true } rest
  "--fail-on-sampled" : rest -> parse options { failSampled = true } rest
  "--fail-on-assumptions" : rest -> parse options { failAssumed = true } rest
  "--fail-on-partial" : rest -> parse options { failPartial = true } rest
  "--allow" : name : rest -> parse options { allow = snoc options.allow name } rest
  "--backend-es" : rest -> parse (tell []) rest
  "--int-tags" : rest -> parse (tell [ "--int-tags" ]) rest
  "--directives" : file : rest -> parse (tell [ "--directives", file ]) rest
  name : rest | isNothing (stripPrefix (Pattern "-") name) -> parse options { modules = snoc options.modules name } rest
  _ -> Nothing
  where
  tell args = options { backend = Just (fromMaybe [] options.backend <> args) }
  nonNegative s = Int.fromString s >>= \n -> if n >= 0 then Just n else Nothing

check :: Options -> Aff Boolean
check options = bracket (liftEffect (acquire options.output)) liftEffect \_ -> do
  jobs <- liftEffect (configure options.settings.jobs)
  start <- liftEffect stats
  { modules, compileHit } <- load options
  let
    env = mkEnv Set.empty modules
    chosen = if null options.modules then Array.fromFoldable (Map.values modules) else mapMaybe (flip Map.lookup modules) (Array.nub options.modules)
    selected loc = maybe true (_ == showQName loc.name) options.target
    theorems = filter selected (concatMap (theoremsIn env) chosen)
    checks = filter (selected <<< _.loc) (concatMap (checksIn env) chosen)
    count = Array.length theorems + Array.length checks
  when (count == 0) (fail "No matching theorems or checks found")
  when (isJust options.settings.replay && (options.list || isNothing options.target || map _.kind checks /= [ Orders ]))
    (fail "Use --replay with --check MODULE.name for one order check")
  loaded <- liftEffect stats
  let
    overlap = jobs > 1 && not (options.list || null checks || null theorems)
    workers = if overlap then min (Array.length checks) (if compileHit then jobs - 1 else (jobs + 1) / 2) else jobs

    timed :: forall a. Aff a -> Aff { value :: a, ms :: Number }
    timed action = do
      before <- liftEffect stats
      value <- action
      after <- liftEffect stats
      pure { value, ms: after.ms - before.ms }
    proofs = timed if options.list || null theorems then pure [] else prove (joinPath [ options.output, ".prove" ]) env theorems
    runChecks = timed if options.list || null checks then pure [] else explore options.output options.backend options.settings { jobs = workers } options.limits checks
  Tuple checked proved <-
    if overlap then
      -- Let Node finish writing the explorer request before translating proofs
      -- synchronously. Otherwise workers wait for EOF until translation ends.
      sequential (Tuple <$> parallel runChecks <*> parallel (delay (Milliseconds 0.0) *> proofs))
    else do
      p <- proofs
      flip Tuple p <$> runChecks
  let
    reports = proved.value
    verdicts = checked.value
  done <- liftEffect stats
  let
    base kind loc = { name: showQName loc.name, kind, path: loc.path, position: loc.pos, verdict: "listed", reason: "listed", text: "", assumptions: [] :: Array String, partial: [] :: Array String, replay: Nothing :: Maybe String, discovered: 0, expanded: 0 }
    inventory = map (base "theorem") theorems <> map (\c -> base (kindName c.kind) c.loc) checks
    proofResult loc { report: r, reason } =
      let
        ok = null r.failures && elem loc.name r.proved
      in
        (base "theorem" loc) { verdict = if ok then "proved" else "failed", reason = reason, text = joinWith "\n" (map _.message r.failures), assumptions = map showQName r.assumed, partial = map showQName r.partial }
    checkResult c =
      let
        result = (base (kindName c.kind) c.loc) { reason = c.reason, replay = c.replay, discovered = c.discovered, expanded = c.expanded }
      in
        case c.verdict of
          Checked text -> result { verdict = "checked", text = text }
          Sampled text -> result { verdict = "sampled", text = text }
          Failed text -> result { verdict = "failed", text = text }
    results = if options.list then inventory else Array.zipWith proofResult theorems reports <> map checkResult verdicts
    denied = Array.any (\name -> not (elem name options.allow))
    rejected = map _.name (filter (\r -> options.failSampled && r.verdict == "sampled" || options.failAssumed && denied r.assumptions || options.failPartial && denied r.partial) results)
    success = null rejected && Array.all (\r -> r.verdict /= "failed") results && Array.length results == count
    finished = Array.length (filter (\r -> not (elem r.reason [ "listed", "unsupported", "proof-timeout", "limit", "execution-error", "timeout", "invalid-replay", "step-limit", "unrepeatable" ])) results)
    timings = { loadMs: loaded.ms - start.ms, leanMs: proved.ms, checksMs: checked.ms }
    backend = if isJust options.backend then "purs-backend-es" else "purs"
  if options.json then log (stringify (encodeJson { success, results, rejected, backend, limits: options.limits, settings: options.settings { jobs = jobs }, timings, compileHit, cacheHits: done.hits, discovered: count, attempted: if options.list then 0 else count, finished }))
  else if options.list then for_ inventory \r -> log (r.kind <> " " <> r.name)
  else do
    log (render (fold (map _.report reports)) verdicts).text
    for_ results \r -> for_ r.replay \path -> log ("Replay with --check " <> r.name <> " --replay " <> path)
    unless (null rejected) (log ("Rejected by policy: " <> joinWith ", " rejected))
  pure success

-- | Compiles the project, and reads the modules with theorems and checks, and everything
-- | that those with theorems import.
load :: Options -> Aff { modules :: Loaded, compileHit :: Boolean }
load options = do
  globs <- succeed "spago" ([ "sources", "--json" ] <> package) >>= orThrow <<< parsed decodeJson "Spago's list of sources"
  let sources = mapMaybe (stripSuffix (Pattern "**/*.purs")) globs
  present <- liftEffect (traverse exists (filter (contains (Pattern ".spago/p/")) sources))
  unless (and present) (void (succeed "spago" ([ "fetch" ] <> package)))
  -- Spago won't let the compiler write anything but JavaScript. A separate folder leaves
  -- `output` alone.
  liftEffect (mkdir' open { recursive: true, mode: mkPerms all all all })
  -- Historical output may contain modules renamed in place. Only the
  -- compiler graph of the current package can identify live artifacts.
  graph :: Object.Object { path :: String, depends :: Array String } <- succeed "purs" ([ "graph" ] <> globs) >>= orThrow <<< parsed decodeJson "compiler graph"
  let
    live = Object.toUnfoldable graph <#> \(Tuple name m) -> { name, path: m.path, imports: m.depends }
    liveMap = Map.fromFoldable (map (\m -> Tuple m.name m) live)
    importsOf name = maybe Set.empty (Set.fromFoldable <<< filter (flip Map.member liveMap) <<< _.imports) (Map.lookup name liveMap)
    importedBy = foldl (\acc m -> foldl (\a imp -> Map.insertWith Set.union imp (Set.singleton m.name) a) acc m.imports) Map.empty live
    dependentsOf seeds = Set.difference (closure (\n -> fromMaybe Set.empty (Map.lookup n importedBy)) seeds) seeds
    proofUsers = dependentsOf (Set.singleton "Proof")
    checkUsers = dependentsOf (Set.fromFoldable [ "Proof.Concurrent", "Proof.Machine" ])
    requested = case options.target, Array.null options.modules of
      Just target, true -> [ joinWith "." (Array.dropEnd 1 (split (Pattern ".") target)) ]
      _, _ -> Array.nub options.modules
    missing = filter (\name -> not (Map.member name liveMap)) requested
  unless (null missing) (fail ((if Array.length missing == 1 then "Module not found: " else "Modules not found: ") <> joinWith ", " missing))
  let
    requestedSet = Set.fromFoldable requested
    proofStarts = if null requested then proofUsers else Set.intersection requestedSet proofUsers
    checkStarts = if null requested then checkUsers else Set.intersection requestedSet checkUsers
    needed = Set.union (closure importsOf proofStarts) (Set.intersection checkUsers (closure importsOf checkStarts))
    selected = Map.filterKeys (flip Set.member needed) liveMap
  -- The graph supplies source paths. Compile originals and opened copies together.
  copies <- liftEffect (for (Array.fromFoldable selected) copyOf)
  compilerVersion <- succeed "purs" [ "--version" ]
  let inputs = map (\m -> { name: m.name, path: m.path }) live <> copies
  cache <- liftEffect (compilation options.output compilerVersion inputs)
  unless cache.hit do
    compile (globs <> map _.path copies)
    liftEffect cache.save
  modules <- for selected \m -> do
    core <- orThrow <<< parsed decodeModule m.name =<< textOf m.name "corefn.json"
    unless (core.name == m.name && core.path == m.path) (fail ("Stale compiler output for " <> m.name))
    { core, docs: _ } <$> (orThrow <<< parsed decodeDocs core.name =<< textOf (openPrefix <> core.name) "docs.json")
  pure { modules, compileHit: cache.hit }
  where
  package = maybe [] (\name -> [ "-p", name ]) options.package
  compile files = void (succeed "purs" ([ "compile", "--codegen", "corefn,docs,js", "--output", options.output ] <> files))
  succeed program' args = do
    result <- run program' args
    -- `purs` has its errors in the first and its progress in the other, `spago` all in the other.
    when (result.status /= 0) (fail (program' <> " failed\n" <> if result.stdout == "" then result.stderr else result.stdout))
    pure result.stdout

  -- The compiler only describes what a module exports. To learn the types of the rest, it
  -- gets a copy of the module without its export list, with everything on the line it was.
  open = joinPath [ options.output, ".prove", "open" ]
  writeIfChanged path content = do
    already <- exists path
    same <- if already then (_ == content) <$> readTextFile UTF8 path else pure false
    unless same (writeTextFile UTF8 path content)
  copyOf core = do
    source <- readTextFile UTF8 core.path
    opened <- maybe (throw (core.path <> ": can't tell what this module exports")) pure (openSource source)
    let file = joinPath [ open, core.name ]
    writeIfChanged (file <> ".purs") opened
    for_ (stripSuffix (Pattern ".purs") core.path) \path -> do
      isForeign <- exists (path <> ".js")
      let targetJs = file <> ".js"
      if isForeign then
        writeIfChanged targetJs =<< readTextFile UTF8 (path <> ".js")
      else
        whenM (exists targetJs) (unlink targetJs)
    pure { name: openPrefix <> core.name, path: file <> ".purs" }

  textOf folder file = liftEffect (readTextFile UTF8 (joinPath [ options.output, folder, file ]))

  parsed :: forall a. (Json -> Either JsonDecodeError a) -> String -> String -> Either String a
  parsed decode what = lmap (\e -> what <> ": " <> printJsonDecodeError e) <<< (decode <=< parseJson)

  orThrow :: forall a. Either String a -> Aff a
  orThrow = either fail pure

-- | Rewrites a PureScript module header to use `openPrefix` and drops any export list,
-- | preserving exact line numbers and handling comments (including nested block comments).
openSource :: String -> Maybe String
openSource source = do
  let start0 = if CU.charAt 0 source == Just '\xFEFF' then 1 else 0
  i0 <- skipTrivia start0
  afterModule <- keyword "module" i0
  nameStart <- skipTrivia afterModule
  nameEnd <- scanModuleName nameStart
  afterName <- skipTrivia nameEnd
  if CU.charAt afterName source == Just '(' then do
    afterExports <- skipParens 1 (afterName + 1)
    beforeWhere <- skipTrivia afterExports
    _ <- keyword "where" beforeWhere
    let newlines = Array.length (split (Pattern "\n") (CU.slice afterName afterExports source)) - 1
    let replacement = if newlines > 0 then power "\n" newlines else " "
    pure (CU.slice 0 nameStart source <> openPrefix <> CU.slice nameStart afterName source <> replacement <> CU.slice afterExports len source)
  else do
    _ <- keyword "where" afterName
    pure (CU.slice 0 nameStart source <> openPrefix <> CU.slice nameStart len source)
  where
  len = CU.length source

  isSpace c = c == ' ' || c == '\t' || c == '\r' || c == '\n'
  isUpper c = c >= 'A' && c <= 'Z'
  isLower c = c >= 'a' && c <= 'z'
  isDigit c = c >= '0' && c <= '9'
  isIdentChar c = isUpper c || isLower c || isDigit c || c == '_' || c == '\''

  keyword word i =
    let
      end = i + CU.length word
    in
      if CU.slice i end source == word && not (maybe false isIdentChar (CU.charAt end source)) then Just end
      else Nothing

  skipLine i = case CU.charAt i source of
    Nothing -> i
    Just '\n' -> i
    Just _ -> skipLine (i + 1)

  skipBlock depth i
    | depth == 0 = Just i
    | i >= len = Nothing
    | CU.slice i (i + 2) source == "{-" = skipBlock (depth + 1) (i + 2)
    | CU.slice i (i + 2) source == "-}" = skipBlock (depth - 1) (i + 2)
    | otherwise = skipBlock depth (i + 1)

  skipTrivia i
    | i >= len = Just i
    | maybe false isSpace (CU.charAt i source) = skipTrivia (i + 1)
    | CU.slice i (i + 2) source == "--" = skipTrivia (skipLine (i + 2))
    | CU.slice i (i + 2) source == "{-" = skipBlock 1 (i + 2) >>= skipTrivia
    | otherwise = Just i

  scanSegment i = case CU.charAt i source of
    Just c | isUpper c -> Just (scanRest (i + 1))
    _ -> Nothing
    where
    scanRest j = if maybe false isIdentChar (CU.charAt j source) then scanRest (j + 1) else j

  scanModuleName i = do
    end <- scanSegment i
    if CU.charAt end source == Just '.' then scanModuleName (end + 1) else Just end

  skipParens depth i
    | depth == 0 = Just i
    | i >= len = Nothing
    | CU.slice i (i + 2) source == "--" = skipParens depth (skipLine (i + 2))
    | CU.slice i (i + 2) source == "{-" = skipBlock 1 (i + 2) >>= skipParens depth
    | CU.charAt i source == Just '(' = skipParens (depth + 1) (i + 1)
    | CU.charAt i source == Just ')' = skipParens (depth - 1) (i + 1)
    | otherwise = skipParens depth (i + 1)
