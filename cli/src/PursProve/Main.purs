module PursProve.Main (main) where

import Prelude

import Control.Parallel (parallel, sequential)
import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, printJsonDecodeError)
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Array (any, concatMap, drop, elem, filter, filterA, mapMaybe, null, snoc)
import Data.Array as Array
import Data.Bifunctor (lmap)
import Data.Either (Either(..), either)
import Data.Foldable (and, for_)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Int as Int
import Data.Lazy (defer, force)
import Data.List (List(..), fromFoldable, (:))
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, isNothing, maybe)
import Data.Set as Set
import Data.String (Pattern(..), contains, joinWith, split, stripPrefix, stripSuffix)
import Data.String.Regex (replace', test)
import Data.String.Regex.Flags (noFlags)
import Data.String.Regex.Unsafe (unsafeRegex)
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, runAff_)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Class.Console (log)
import Effect.Exception (message, throw)
import Node.Encoding (Encoding(..))
import Node.FS.Perms (all, mkPerms)
import Node.FS.Sync (exists, mkdir', readTextFile, readdir, writeTextFile)
import Node.Process as Process
import PursProve.Check (render)
import PursProve.CoreFn (decodeModule)
import PursProve.Docs (decodeDocs, openPrefix)
import PursProve.Env (Loaded, closure)
import PursProve.Explore (Limits, checksIn, explore, usesChecks)
import PursProve.Lean (prove)
import PursProve.Run (fail, run)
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
  --help         Show this text"""

main :: Effect Unit
main = do
  args <- drop 2 <$> Process.argv
  if elem "--help" args then log usage
  else runAff_ finish (maybe (fail usage) check (parse defaults (fromFoldable args)))
  where
  finish = case _ of
    Left e -> Console.error (message e) *> Process.exit' 2
    Right ok -> unless ok (Process.exit' 1)
  defaults = { output: ".purs-prove/output", package: Nothing, modules: [], backend: Nothing, limits: { orders: 100000, states: 1000000, samples: 0, seed: 1 } }

parse :: Options -> List String -> Maybe Options
parse options = case _ of
  Nil -> Just options
  "-p" : name : rest -> parse options { package = Just name } rest
  "--output" : folder : rest -> parse options { output = folder } rest
  "--orders" : n : rest | Just orders <- Int.fromString n -> parse options { limits { orders = orders } } rest
  "--states" : n : rest | Just states <- Int.fromString n -> parse options { limits { states = states } } rest
  "--samples" : n : rest | Just samples <- Int.fromString n -> parse options { limits { samples = samples } } rest
  "--seed" : n : rest | Just seed <- Int.fromString n -> parse options { limits { seed = seed } } rest
  "--backend-es" : rest -> parse (tell []) rest
  "--int-tags" : rest -> parse (tell [ "--int-tags" ]) rest
  "--directives" : file : rest -> parse (tell [ "--directives", file ]) rest
  name : rest | isNothing (stripPrefix (Pattern "-") name) -> parse options { modules = snoc options.modules name } rest
  _ -> Nothing
  where
  tell args = options { backend = Just (fromMaybe [] options.backend <> args) }

check :: Options -> Aff Boolean
check options = do
  modules <- load options
  let
    chosen = if null options.modules then Array.fromFoldable (Map.values modules) else mapMaybe (flip Map.lookup modules) options.modules
    theorems = concatMap theoremsIn chosen
    checks = concatMap checksIn chosen
  when (null theorems && null checks) (fail "No theorems or checks found")
  { report, verdicts } <- sequential $ { report: _, verdicts: _ }
    <$> parallel (if null theorems then mempty else prove (options.output <> "/.prove") modules theorems)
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
  folders <- liftEffect (readdir options.output >>= filterA (\n -> exists (options.output <> "/" <> n <> "/corefn.json")) <<< filter (isNothing <<< stripPrefix (Pattern openPrefix)))
  texts <- Map.fromFoldable <$> for folders \name -> Tuple name <$> textOf name "corefn.json"
  let
    -- Most modules never have to be parsed.
    cores = mapWithIndex (\name text -> defer \_ -> parsed decodeModule name text) texts
    imports name = case force <$> Map.lookup name cores of
      Just (Right core) -> Set.fromFoldable (filter (flip Map.member cores) core.imports)
      _ -> Set.empty
    mentionsProof name = maybe false (contains (Pattern "\"moduleName\":[\"Proof\"")) (Map.lookup name texts)
  starts <- traverse (orThrow <<< force) (Array.fromFoldable (Map.values (Map.filterKeys mentionsProof cores)))
    -- What was compiled before stays behind, from another package or a module that is gone.
    >>= filterA (\core -> liftEffect (exists core.path)) <<< filter (\core -> any (\folder -> isJust (stripPrefix (Pattern folder) core.path)) sources)
  let
    named f = Set.fromFoldable (map _.name (filter f starts))
    needed = Set.union (closure imports (named (elem "Proof" <<< _.imports))) (named usesChecks)
  found <- traverse (orThrow <<< force) (Map.filterKeys (flip Set.member needed) cores)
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
  open = options.output <> "/.prove/open"
  header = unsafeRegex "^((?:\\s|--.*|\\{-[\\s\\S]*?-\\})*module\\s+)([\\w.]+)(\\s*\\([\\s\\S]*?\\))?(?=\\s*where\\b)" noFlags
  opened _ groups = case groups of
    [ Just start, Just name, list ] -> start <> openPrefix <> name <> joinWith "" (map (const "\n") (drop 1 (split (Pattern "\n") (fromMaybe "" list))))
    _ -> ""
  copyOf core = do
    source <- readTextFile UTF8 core.path
    unless (test header source) (throw (core.path <> ": can't tell what this module exports"))
    let file = open <> "/" <> core.name
    writeTextFile UTF8 (file <> ".purs") (replace' header opened source)
    for_ (stripSuffix (Pattern ".purs") core.path) \path -> do
      isForeign <- exists (path <> ".js")
      when isForeign (writeTextFile UTF8 (file <> ".js") =<< readTextFile UTF8 (path <> ".js"))
    pure (file <> ".purs")

  textOf folder file = liftEffect (readTextFile UTF8 (joinWith "/" [ options.output, folder, file ]))

  parsed :: forall a. (Json -> Either JsonDecodeError a) -> String -> String -> Either String a
  parsed decode what = lmap (\e -> what <> ": " <> printJsonDecodeError e) <<< (decode <=< parseJson)

  orThrow :: forall a. Either String a -> Aff a
  orThrow = either fail pure
