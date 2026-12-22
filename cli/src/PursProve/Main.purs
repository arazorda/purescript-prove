module PursProve.Main (main) where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, printJsonDecodeError)
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Array (concatMap, drop, elem, filter, filterA, mapMaybe, null, snoc)
import Data.Array as Array
import Data.Array.NonEmpty as NonEmpty
import Data.Either (Either(..), either)
import Data.Foldable (for_)
import Data.Int as Int
import Data.List (List(..), fromFoldable, (:))
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isNothing, maybe)
import Data.Set as Set
import Data.String (Pattern(..), joinWith, split, stripPrefix, stripSuffix, trim)
import Data.String.Regex (match, replace, replace', test)
import Data.String.Regex.Flags (global, noFlags)
import Data.String.Regex.Unsafe (unsafeRegex)
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (error, log)
import Effect.Exception (message, throw, try)
import Node.Encoding (Encoding(..))
import Node.FS.Perms (all, mkPerms)
import Node.FS.Sync (exists, mkdir', readTextFile, readdir, writeTextFile)
import Node.Process as Process
import PursProve.Check (Report, judge, program, render)
import PursProve.CoreFn (decodeModule)
import PursProve.Docs (decodeDocs, openPrefix)
import PursProve.Env (Loaded, closure)
import PursProve.Explore (Limits, checksIn, explore, usesChecks)
import PursProve.Run (packageRoot, run)
import PursProve.Translate (Loc, theoremsIn, translate)

type Options = { output :: String, package :: Maybe String, modules :: Array String, limits :: Limits }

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
  --help         Show this text"""

main :: Effect Unit
main = do
  args <- drop 2 <$> Process.argv
  if elem "--help" args then log usage
  else do
    result <- try (maybe (throw usage) check (parse defaults (fromFoldable args)))
    case result of
      Left e -> error (message e) *> Process.exit' 2
      Right ok -> unless ok (Process.exit' 1)
  where
  defaults = { output: ".purs-prove/output", package: Nothing, modules: [], limits: { orders: 100000, states: 1000000, samples: 0, seed: 1 } }

parse :: Options -> List String -> Maybe Options
parse options = case _ of
  Nil -> Just options
  "-p" : name : rest -> parse options { package = Just name } rest
  "--output" : folder : rest -> parse options { output = folder } rest
  "--orders" : n : rest | Just orders <- Int.fromString n -> parse options { limits { orders = orders } } rest
  "--states" : n : rest | Just states <- Int.fromString n -> parse options { limits { states = states } } rest
  "--samples" : n : rest | Just samples <- Int.fromString n -> parse options { limits { samples = samples } } rest
  "--seed" : n : rest | Just seed <- Int.fromString n -> parse options { limits { seed = seed } } rest
  name : rest | isNothing (stripPrefix (Pattern "-") name) -> parse options { modules = snoc options.modules name } rest
  _ -> Nothing

check :: Options -> Effect Boolean
check options = do
  modules <- load options
  let
    chosen = if null options.modules then Array.fromFoldable (Map.values modules) else mapMaybe (flip Map.lookup modules) options.modules
    theorems = concatMap theoremsIn chosen
    checks = concatMap checksIn chosen
  when (null theorems && null checks) (throw "No theorems or checks found")
  report <- if null theorems then pure { proved: [], failures: [], assumed: [], partial: [] } else prove options modules theorems
  verdicts <- if null checks then pure [] else explore options.output options.limits checks
  let { ok, text } = render report verdicts
  log text
  pure ok

prove :: Options -> Loaded -> Array Loc -> Effect Report
prove options modules theorems = do
  root <- packageRoot
  models <- readTextFile UTF8 (root <> "/lean/Models.lean")
  toolchain <- trim <$> readTextFile UTF8 (root <> "/lean-toolchain")
  let
    nameIn = match (unsafeRegex "^(?:@\\[.*?\\] )?(?:def|abbrev|opaque|inductive|structure) ((?:«[^»]*»|[\\w.'])+)" noFlags) >=> flip NonEmpty.index 1 >=> identity
    names = map (replace (unsafeRegex "[«»]" global) "") (mapMaybe nameIn (split (Pattern "\n") models))
    output = translate (Set.fromFoldable names) modules theorems
    file = options.output <> "/.prove/Proofs.lean"
  writeTextFile UTF8 file (program models theorems output)
  -- Lean's version is pinned, because its automation changes between releases.
  { stdout, stderr } <- run "elan" [ "run", "--install", toolchain, "lean", "--json", "-DmaxErrors=0", file ]
  when (stdout == "") (throw ("Lean didn't run\n" <> stderr))
  either throw pure (judge models theorems output stdout)

-- | Compiles the project, and reads the modules with theorems and checks, and everything
-- | that those with theorems import.
load :: Options -> Effect Loaded
load options = do
  void (succeed "spago" ([ "fetch", "--quiet" ] <> package))
  globs <- succeed "spago" ([ "sources", "--json", "--quiet" ] <> package) >>= parsed decodeJson "Spago's list of sources"
  -- Spago won't let the compiler write anything but JavaScript. A separate folder leaves
  -- `output` alone.
  compile globs
  mkdir' open { recursive: true, mode: mkPerms all all all }
  folders <- readdir options.output
  cores <- filterA (\n -> exists (options.output <> "/" <> n <> "/corefn.json")) (filter (isNothing <<< stripPrefix (Pattern openPrefix)) folders)
    >>= traverse (flip (readJson decodeModule) "corefn.json")
    -- Folders of deleted modules stay behind.
    >>= filterA (\core -> exists core.path)
  let
    byName = Map.fromFoldable (map (\core -> Tuple core.name core) cores)
    named f = Set.fromFoldable (map _.name (filter f cores))
    imports name = maybe Set.empty (Set.fromFoldable <<< filter (flip Map.member byName) <<< _.imports) (Map.lookup name byName)
    needed = Set.union (closure imports (named (elem "Proof" <<< _.imports))) (named usesChecks)
    found = Map.filterKeys (flip Set.member needed) byName
  copies <- for (Array.fromFoldable found) copyOf
  compile (globs <> copies)
  for found \core -> { core, docs: _ } <$> readJson decodeDocs (openPrefix <> core.name) "docs.json"
  where
  package = maybe [] (\name -> [ "-p", name ]) options.package
  compile files = void (succeed "purs" ([ "compile", "--codegen", "corefn,docs,js", "--output", options.output ] <> files))
  succeed program' args = do
    result <- run program' args
    when (result.status /= 0) (throw (program' <> " failed\n" <> result.stdout <> result.stderr))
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

  readJson :: forall a. (Json -> Either JsonDecodeError a) -> String -> String -> Effect a
  readJson decode folder name = let path = joinWith "/" [ options.output, folder, name ] in parsed decode path =<< readTextFile UTF8 path

  parsed :: forall a. (Json -> Either JsonDecodeError a) -> String -> String -> Effect a
  parsed decode what = either (\e -> throw (what <> ": " <> printJsonDecodeError e)) pure <<< (decode <=< parseJson)
