module PursProve.Main (Options, defaults, main, openSource, parseArgs) where

import Prelude

import Control.Parallel (parallel, sequential)
import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, printJsonDecodeError, (.:))
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Array (any, concatMap, drop, elem, filter, filterA, foldl, mapMaybe, null, snoc)
import Data.Array as Array
import Data.Bifunctor (lmap)
import Data.Either (Either(..), either)
import Data.Foldable (and, for_)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Int as Int
import Data.Lazy (defer, force)
import Data.List (List(..), fromFoldable, (:))
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isNothing, maybe)
import Data.Monoid (power)
import Data.Set as Set
import Data.String (Pattern(..), contains, joinWith, split, stripPrefix, stripSuffix)
import Data.String.CodeUnits as CU
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, runAff_)
import Effect.Class (liftEffect)
import Effect.Class.Console (log)
import Effect.Console as Console
import Effect.Exception (message, throw)
import Node.Encoding (Encoding(..))
import Node.FS.Perms (all, mkPerms)
import Node.FS.Sync (exists, mkdir', readTextFile, readdir, unlink, writeTextFile)
import Node.Process as Process
import PursProve.Check (render)
import PursProve.CoreFn (decodeModule)
import PursProve.Docs (decodeDocs, openPrefix)
import PursProve.Env (Loaded, closure)
import PursProve.Explore (Limits, checksIn, explore)
import PursProve.Lean (prove)
import PursProve.Run (cliFolder, fail, isInside, joinPath, run)
import PursProve.Translate (theoremsIn)

type Options = { output :: String, package :: Maybe String, modules :: Array String, backend :: Maybe (Array String), limits :: Limits }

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
  --backend-es   Run checks on what `purs-backend-es` makes of the project
  --int-tags, --directives FILE
                 The same, and tells it this
  --help         Show this text
  --version      Show the version"""

defaults :: Options
defaults = { output: ".purs-prove/output", package: Nothing, modules: [], backend: Nothing, limits: { orders: 100000, states: 1000000, samples: 0, seed: 1 } }

main :: Effect Unit
main = do
  args <- drop 2 <$> Process.argv
  if elem "--help" args then log usage
  else if elem "--version" args then log =<< version
  else runAff_ finish (maybe (fail usage) check (parseArgs args))
  where
  finish = case _ of
    Left e -> Console.error (message e) *> Process.exit' 2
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
  "--backend-es" : rest -> parse (tell []) rest
  "--int-tags" : rest -> parse (tell [ "--int-tags" ]) rest
  "--directives" : file : rest -> parse (tell [ "--directives", file ]) rest
  name : rest | isNothing (stripPrefix (Pattern "-") name) -> parse options { modules = snoc options.modules name } rest
  _ -> Nothing
  where
  tell args = options { backend = Just (fromMaybe [] options.backend <> args) }
  nonNegative s = Int.fromString s >>= \n -> if n >= 0 then Just n else Nothing

check :: Options -> Aff Boolean
check options = do
  modules <- load options
  let
    chosen = if null options.modules then Array.fromFoldable (Map.values modules) else mapMaybe (flip Map.lookup modules) (Array.nub options.modules)
    theorems = concatMap theoremsIn chosen
    checks = concatMap checksIn chosen
  when (null theorems && null checks) (fail "No theorems or checks found")
  { report, verdicts } <- sequential $ { report: _, verdicts: _ }
    <$> parallel (if null theorems then mempty else prove (joinPath [ options.output, ".prove" ]) modules theorems)
    <*> parallel (if null checks then mempty else explore options.output options.backend options.limits checks)
  let { ok, text } = render report verdicts
  log text
  pure ok

-- | Compiles the project, and reads the modules with theorems and checks, and everything
-- | that those with theorems import.
load :: Options -> Aff Loaded
load options = do
  globs <- succeed "spago" ([ "sources", "--json" ] <> package) >>= orThrow <<< parsed decodeJson "Spago's list of sources"
  let sources = mapMaybe (stripSuffix (Pattern "**/*.purs")) globs
  present <- liftEffect (traverse exists (filter (contains (Pattern ".spago/p/")) sources))
  unless (and present) (void (succeed "spago" ([ "fetch" ] <> package)))
  -- Spago won't let the compiler write anything but JavaScript. A separate folder leaves
  -- `output` alone.
  compile globs
  liftEffect (mkdir' open { recursive: true, mode: mkPerms all all all })
  folders <- liftEffect (readdir options.output >>= filterA (\n -> exists (joinPath [ options.output, n, "corefn.json" ])) <<< filter (isNothing <<< stripPrefix (Pattern openPrefix)))
  texts <- Map.fromFoldable <$> for folders \name -> Tuple name <$> textOf name "corefn.json"
  allMetas <- for (Map.toUnfoldable texts :: Array (Tuple String String)) \(Tuple name text) -> orThrow (parseMeta name text)
  -- What was compiled before stays behind, from another package or a module that is gone.
  live <- filterA (\m -> liftEffect (exists m.path)) (filter (\m -> any (\folder -> isInside folder m.path) sources) allMetas)
  let
    liveMap = Map.fromFoldable (map (\m -> Tuple m.name m) live)
    importsOf name = maybe Set.empty (Set.fromFoldable <<< filter (flip Map.member liveMap) <<< _.imports) (Map.lookup name liveMap)
    importedBy = foldl (\acc m -> foldl (\a imp -> Map.insertWith Set.union imp (Set.singleton m.name) a) acc m.imports) Map.empty live
    dependentsOf seeds = Set.difference (closure (\n -> fromMaybe Set.empty (Map.lookup n importedBy)) seeds) seeds
    proofUsers = dependentsOf (Set.singleton "Proof")
    checkUsers = dependentsOf (Set.fromFoldable [ "Proof.Concurrent", "Proof.Machine" ])
    requested = Array.nub options.modules
    missing = filter (\name -> not (Map.member name liveMap)) requested
  unless (null missing) (fail ((if Array.length missing == 1 then "Module not found: " else "Modules not found: ") <> joinWith ", " missing))
  let
    requestedSet = Set.fromFoldable requested
    proofStarts = if null requested then proofUsers else Set.intersection requestedSet proofUsers
    checkStarts = if null requested then checkUsers else Set.intersection requestedSet checkUsers
    needed = Set.union (closure importsOf proofStarts) checkStarts
    -- Most modules never have to be parsed in full.
    cores = mapWithIndex (\name text -> defer \_ -> parsed decodeModule name text) texts
  found <- traverse (orThrow <<< force) (Map.filterKeys (flip Set.member needed) cores)
  if Map.isEmpty found then pure Map.empty
  else do
    copies <- liftEffect (for (Array.fromFoldable found) copyOf)
    compile (globs <> copies)
    for found \core -> { core, docs: _ } <$> (orThrow <<< parsed decodeDocs core.name =<< textOf (openPrefix <> core.name) "docs.json")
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
    pure (file <> ".purs")

  textOf folder file = liftEffect (readTextFile UTF8 (joinPath [ options.output, folder, file ]))

  decodeMeta :: Json -> Either JsonDecodeError { name :: String, path :: String, imports :: Array String }
  decodeMeta json = do
    o <- decodeJson json
    imports :: Array { moduleName :: Array String } <- o .: "imports"
    { name: _, path: _, imports: map (joinWith "." <<< _.moduleName) imports }
      <$> (joinWith "." <$> o .: "moduleName")
      <*> o .: "modulePath"

  -- Only reads the small tail of `corefn.json` where `imports`, `moduleName` and `modulePath` sit.
  parseMeta :: String -> String -> Either String { name :: String, path :: String, imports :: Array String }
  parseMeta name text = case CU.lastIndexOf (Pattern ",\"imports\":[") text of
    Just i -> case parsed decodeMeta name ("{" <> CU.drop (i + 1) text) of
      Right meta -> Right meta
      Left _ -> parsed decodeMeta name text
    Nothing -> parsed decodeMeta name text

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
