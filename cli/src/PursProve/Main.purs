module PursProve.Main (main) where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, printJsonDecodeError)
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Array (concat, concatMap, elem, filter, filterA, null, uncons)
import Data.Array as Array
import Data.Either (Either(..), either)
import Data.Foldable (foldl, for_)
import Data.Int as Int
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.String (joinWith)
import Data.String as String
import Data.Traversable (for)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (error, log)
import Effect.Exception (message, throw, try)
import Node.Encoding (Encoding(..))
import Node.FS.Perms (mkPerms, all) as Perms
import Node.FS.Stats (modifiedTime)
import Node.FS.Sync (exists, mkdir', readTextFile, readdir, stat, writeTextFile)
import Node.Path as Path
import Node.Process as Process
import PursProve.Check (Report, judge, nothing, program, render, succeeded)
import PursProve.CoreFn (Module, decodeModule)
import PursProve.Docs (Docs, decodeDocs, openPrefix)
import PursProve.Env (Loaded, mkEnv, reachableModules)
import PursProve.Explore (checksIn, explore, usesChecks)
import PursProve.Open (openCopy)
import PursProve.Run (packageRoot, run)
import PursProve.Translate (Loc, theoremsIn, translate)

type Options =
  { build :: Boolean
  , output :: String
  , package :: Maybe String
  , modules :: Array String
  , orders :: Int
  , states :: Int
  , samples :: Int
  , seed :: Int
  }

-- | The modules to look at, and which of them have theorems and checks.
type Project = { modules :: Loaded, roots :: Array String, checked :: Array String }

usage :: String
usage = joinWith "\n"
  [ "Usage: purs-prove [options] [MODULE...]"
  , ""
  , "Compiles the project, proves every theorem in it, and runs every check of a"
  , "concurrent program or a state machine, or only those in the given modules."
  , "Exits with 1 if any of them fails."
  , ""
  , "  -p, --package NAME  The spago package to build"
  , "  --output DIR        Where compiled modules go (default: .purs-prove/output)"
  , "  --no-build          Check what is in the output folder. It must have been compiled"
  , "                      with `--codegen corefn,docs,js`"
  , "  --orders N          How many orders to try for each check (default: 100000)"
  , "  --states N          How many states to try for each check (default: 1000000)"
  , "  --samples N         If that isn't all of them, also try N runs at random, and don't"
  , "                      fail if nothing is wrong with those"
  , "  --seed N            Start from another number for other random runs (default: 1)"
  , "  -h, --help          Show this text"
  ]

main :: Effect Unit
main = do
  args <- Array.drop 2 <$> Process.argv
  if elem "--help" args || elem "-h" args then log usage
  else do
    result <- try case parse { build: true, output: ".purs-prove/output", package: Nothing, modules: [], orders: 100000, states: 1000000, samples: 0, seed: 1 } args of
      Left problem -> throw (problem <> "\n\n" <> usage)
      Right options -> check options
    case result of
      Left e -> error (message e) *> Process.exit' 2
      Right ok -> unless ok (Process.exit' 1)

parse :: Options -> Array String -> Either String Options
parse options args = case uncons args of
  Nothing -> Right options
  Just { head: "--no-build", tail } -> parse options { build = false } tail
  Just { head: "--output", tail } -> value tail \v -> options { output = v }
  Just { head: "--orders", tail } -> number "--orders" tail \n -> options { orders = n }
  Just { head: "--states", tail } -> number "--states" tail \n -> options { states = n }
  Just { head: "--samples", tail } -> number "--samples" tail \n -> options { samples = n }
  Just { head: "--seed", tail } -> number "--seed" tail \n -> options { seed = n }
  Just { head: "-p", tail } -> value tail \v -> options { package = Just v }
  Just { head: "--package", tail } -> value tail \v -> options { package = Just v }
  Just { head, tail }
    | String.take 1 head == "-" -> Left ("Unknown option " <> head)
    | otherwise -> parse options { modules = Array.snoc options.modules head } tail
  where
  number name rest set = case uncons rest of
    Just { head, tail } | Just n <- Int.fromString head, n > 0 -> parse (set n) tail
    _ -> Left (name <> " needs a number above zero")
  value rest set = case uncons rest of
    Just { head, tail } -> parse (set head) tail
    Nothing -> Left "An option is missing its value"

check :: Options -> Effect Boolean
check options = do
  globs <- if options.build then Just <$> sources options else pure Nothing
  for_ globs (compile options)
  first <- load options
  loaded <- case globs of
    Just gs -> openUp options gs first
    Nothing -> pure first
  let
    chosen roots = Array.fromFoldable (Map.values loaded.modules) # filter \m ->
      if null options.modules then elem m.core.name roots else elem m.core.name options.modules
    theorems = concatMap theoremsIn (chosen loaded.roots)
    checks = concatMap checksIn (chosen loaded.checked)
  for_ (filter (\m -> not (Map.member m loaded.modules)) options.modules) \m ->
    throw ("There is no module " <> m)
  when (null theorems && null checks) (throw "No theorems or checks found")
  report <- if null theorems then pure nothing else prove options loaded.modules theorems
  explored <-
    if null checks then pure { checked: [], sampled: [], failures: [], timed: [], limited: [] }
    else explore { output: options.output, orders: options.orders, states: options.states, samples: options.samples, seed: options.seed } checks
  log (render report explored)
  pure (succeeded report explored)

prove :: Options -> Loaded -> Array Loc -> Effect Report
prove options modules theorems = do
  let output = translate modules theorems
  let folder = workFolder options
  makeFolder folder
  let file = Path.concat [ folder, "Proofs.lean" ]
  writeTextFile UTF8 file (program theorems output)
  stdout <- runLean file
  either throw pure (judge theorems output stdout)

sources :: Options -> Effect (Array String)
sources options = do
  let
    package = case options.package of
      Just p -> [ "-p", p ]
      Nothing -> []
  fetched <- run "spago" ([ "fetch", "--quiet" ] <> package)
  when (fetched.status == 127) (throw "Can't find spago")
  when (fetched.status /= 0) (throw ("Spago failed\n" <> fetched.stdout <> fetched.stderr))
  listed <- run "spago" ([ "sources", "--json", "--quiet" ] <> package)
  when (listed.status /= 0) (throw ("Spago failed\n" <> listed.stdout <> listed.stderr))
  case decodeJson =<< parseJson listed.stdout of
    Left e -> throw ("Spago's list of sources wasn't understood: " <> printJsonDecodeError e)
    Right gs -> pure gs

-- | Spago won't let the compiler write anything but JavaScript, so this only has it
-- | fetch and list the sources. The compiler then writes into a separate folder,
-- | which leaves `output` alone.
compile :: Options -> Array String -> Effect Unit
compile options globs = do
  compiled <- compiler options globs
  when (compiled.status == 127) (throw "Can't find purs")
  when (compiled.status /= 0) (throw ("The build failed\n" <> compiled.stdout <> compiled.stderr))

compiler :: Options -> Array String -> Effect { status :: Int, stdout :: String, stderr :: String }
compiler options globs = run "purs" ([ "compile", "--codegen", "corefn,docs,js", "--output", options.output ] <> globs)

-- | Reads the types of private definitions too, in the modules the theorems depend
-- | on. Types can lead to more modules, so this repeats until there are no new ones.
openUp :: Options -> Array String -> Project -> Effect Project
openUp options globs first = go [] first
  where
  folder = Path.concat [ workFolder options, "open" ]
  go done loaded = do
    let
      theorems = map _.name (concatMap theoremsIn (Array.fromFoldable (Map.values (Map.filterKeys (flip elem (options.modules <> loaded.roots)) loaded.modules))))
      reached = Array.fromFoldable (Set.fromFoldable loaded.roots <> reachableModules (mkEnv loaded.modules) theorems)
      new = filter (\m -> not (elem m done)) reached
    copies <- Array.catMaybes <$> for new \name -> case Map.lookup name loaded.modules of
      Nothing -> pure Nothing
      Just m -> do
        source <- readTextFile UTF8 m.core.path
        for (openCopy source) \copy -> do
          makeFolder folder
          let file = Path.concat [ folder, name <> ".purs" ]
          writeIfNew file copy
          let foreign_ = String.take (String.length m.core.path - 5) m.core.path <> ".js"
          hasForeign <- exists foreign_
          when hasForeign (readTextFile UTF8 foreign_ >>= writeIfNew (Path.concat [ folder, name <> ".js" ]))
          pure { name, file }
    if null copies then pure loaded
    else do
      -- A copy that doesn't compile leaves its module as it was.
      _ <- compiler options (globs <> map _.file copies)
      opened <- for copies \c -> do
        let docs = Path.concat [ options.output, openPrefix <> c.name, "docs.json" ]
        present <- exists docs
        -- One left over from before the module changed is no use.
        current <- if present then (\a b -> modifiedTime a >= modifiedTime b) <$> stat docs <*> stat c.file else pure false
        if current then Just <<< Tuple c.name <$> readJson decodeDocs docs else pure Nothing
      let modules = foldl (\ms (Tuple name docs) -> Map.update (\m -> Just (m { docs = docs })) name ms) loaded.modules (Array.catMaybes opened)
      go (done <> new) (loaded { modules = modules })

  -- The compiler goes by the time a file was written.
  writeIfNew file text = do
    present <- exists file
    old <- if present then Just <$> readTextFile UTF8 file else pure Nothing
    when (old /= Just text) (writeTextFile UTF8 file text)

-- | Next to the compiled modules, so that checks of different packages don't mix.
workFolder :: Options -> String
workFolder options = Path.concat [ options.output, ".prove" ]

makeFolder :: String -> Effect Unit
makeFolder folder = mkdir' folder { recursive: true, mode: Perms.mkPerms Perms.all Perms.all Perms.all }

-- | Lean's version is pinned, because its automation changes between releases.
runLean :: String -> Effect String
runLean file = do
  root <- packageRoot
  toolchain <- String.trim <$> readTextFile UTF8 (Path.concat [ root, "lean-toolchain" ])
  result <- run "elan" [ "run", "--install", toolchain, "lean", "--json", file ]
  when (result.status == 127) (throw "Lean isn't installed. Get it from https://lean-lang.org/install")
  when (result.stdout == "") (throw ("Lean didn't run\n" <> result.stderr))
  pure result.stdout

-- | Reads the modules that have theorems, and everything they import. Checks run as
-- | they are, so what those import doesn't matter.
load :: Options -> Effect Project
load options = do
  present <- exists options.output
  unless present (throw ("There is no " <> options.output <> " folder"))
  folders <- filter (\n -> String.take (String.length openPrefix) n /= openPrefix) <$> readdir options.output
  names <- filterA (\n -> exists (Path.concat [ options.output, n, "corefn.json" ])) folders
  cores <- for names readCore
  -- Folders of deleted modules stay behind in the output.
  current <- filterA (\c -> exists c.path) cores
  let
    byName = Map.fromFoldable (map (\c -> Tuple c.name c) current)
    roots = map _.name (filter (\c -> elem "Proof" c.imports) current)
    checked = map _.name (filter usesChecks current)
    reach seen todo = case uncons todo of
      Nothing -> seen
      Just { head, tail }
        | Map.member head seen -> reach seen tail
        | otherwise -> case Map.lookup head byName of
            Just c -> reach (Map.insert head c seen) (concat [ c.imports, tail ])
            Nothing -> reach seen tail
  modules <- for (Map.union (reach Map.empty (options.modules <> roots)) (Map.filterKeys (flip elem checked) byName)) \core -> do
    docs <- readDocs core.name
    pure { core, docs }
  pure { modules, roots, checked }
  where
  readCore :: String -> Effect Module
  readCore name = readJson decodeModule (Path.concat [ options.output, name, "corefn.json" ])

  readDocs :: String -> Effect Docs
  readDocs name = readJson decodeDocs (Path.concat [ options.output, name, "docs.json" ])

readJson :: forall a. (Json -> Either JsonDecodeError a) -> String -> Effect a
readJson decode file = do
  text <- readTextFile UTF8 file
  case decode =<< parseJson text of
    Left e -> throw (file <> ": " <> printJsonDecodeError e)
    Right a -> pure a
