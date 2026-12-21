module PursProve.Main (main) where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, printJsonDecodeError)
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Array (concat, concatMap, elem, filter, filterA, null, uncons)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (for_)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String (joinWith)
import Data.String as String
import Data.Traversable (for)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (error, log)
import Effect.Exception (message, throw, try)
import Node.Encoding (Encoding(..))
import Node.FS.Perms (mkPerms, all) as Perms
import Node.FS.Sync (exists, mkdir', readTextFile, readdir, writeTextFile)
import Node.Path as Path
import Node.Process as Process
import PursProve.Check (judge, program, render, succeeded)
import PursProve.CoreFn (Module, decodeModule)
import PursProve.Docs (Docs, decodeDocs)
import PursProve.Run (packageRoot, run)
import PursProve.Translate (Loaded, theoremsIn, translate)

type Options =
  { build :: Boolean
  , output :: String
  , package :: Maybe String
  , modules :: Array String
  }

usage :: String
usage = joinWith "\n"
  [ "Usage: purs-prove [options] [MODULE...]"
  , ""
  , "Compiles the project and checks every theorem in it, or only those in"
  , "the given modules. Exits with 1 if any theorem isn't proved."
  , ""
  , "  -p, --package NAME  The spago package to build"
  , "  --output DIR        Where compiled modules go (default: .purs-prove/output)"
  , "  --no-build          Check what is in the output folder. It must have been compiled"
  , "                      with `--codegen corefn,docs`"
  , "  -h, --help          Show this text"
  ]

main :: Effect Unit
main = do
  args <- Array.drop 2 <$> Process.argv
  if elem "--help" args || elem "-h" args then log usage
  else do
    result <- try case parse { build: true, output: ".purs-prove/output", package: Nothing, modules: [] } args of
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
  Just { head: "-p", tail } -> value tail \v -> options { package = Just v }
  Just { head: "--package", tail } -> value tail \v -> options { package = Just v }
  Just { head, tail }
    | String.take 1 head == "-" -> Left ("Unknown option " <> head)
    | otherwise -> parse options { modules = Array.snoc options.modules head } tail
  where
  value rest set = case uncons rest of
    Just { head, tail } -> parse (set head) tail
    Nothing -> Left "An option is missing its value"

check :: Options -> Effect Boolean
check options = do
  when options.build (build options)
  loaded <- load options
  let
    chosen = Array.fromFoldable (Map.values loaded.modules) # filter \m ->
      if null options.modules then elem m.core.name loaded.roots else elem m.core.name options.modules
    theorems = concatMap theoremsIn chosen
  for_ (filter (\m -> not (Map.member m loaded.modules)) options.modules) \m ->
    throw ("There is no module " <> m)
  if null theorems then throw "No theorems found"
  else do
    let output = translate loaded.modules theorems
    mkdir' ".purs-prove" { recursive: true, mode: Perms.mkPerms Perms.all Perms.all Perms.all }
    let file = ".purs-prove/Proofs.lean"
    writeTextFile UTF8 file (program theorems output)
    stdout <- runLean file
    case judge theorems output stdout of
      Left problem -> throw problem
      Right report -> do
        log (render report)
        pure (succeeded report)

-- | Spago won't let the compiler write anything but JavaScript, so this only has it
-- | fetch and list the sources. The compiler then writes into a separate folder,
-- | which leaves `output` alone.
build :: Options -> Effect Unit
build options = do
  let
    package = case options.package of
      Just p -> [ "-p", p ]
      Nothing -> []
  fetched <- run "spago" ([ "fetch", "--quiet" ] <> package)
  when (fetched.status == 127) (throw "Can't find spago")
  when (fetched.status /= 0) (throw ("Spago failed\n" <> fetched.stdout <> fetched.stderr))
  sources <- run "spago" ([ "sources", "--json", "--quiet" ] <> package)
  when (sources.status /= 0) (throw ("Spago failed\n" <> sources.stdout <> sources.stderr))
  globs <- case decodeJson =<< parseJson sources.stdout of
    Left e -> throw ("Spago's list of sources wasn't understood: " <> printJsonDecodeError e)
    Right gs -> pure (gs :: Array String)
  compiled <- run "purs" ([ "compile", "--codegen", "corefn,docs", "--output", options.output ] <> globs)
  when (compiled.status == 127) (throw "Can't find purs")
  when (compiled.status /= 0) (throw ("The build failed\n" <> compiled.stdout <> compiled.stderr))

-- | Lean's version is pinned, because its automation changes between releases.
runLean :: String -> Effect String
runLean file = do
  root <- packageRoot
  toolchain <- String.trim <$> readTextFile UTF8 (Path.concat [ root, "lean-toolchain" ])
  result <- run "elan" [ "run", "--install", toolchain, "lean", "--json", file ]
  when (result.status == 127) (throw "Lean isn't installed. Get it from https://lean-lang.org/install")
  when (result.stdout == "") (throw ("Lean didn't run\n" <> result.stderr))
  pure result.stdout

-- | Reads the modules that use the Proof library, and everything they import.
load :: Options -> Effect { modules :: Loaded, roots :: Array String }
load options = do
  present <- exists options.output
  unless present (throw ("There is no " <> options.output <> " folder"))
  names <- filterA (\n -> exists (Path.concat [ options.output, n, "corefn.json" ])) =<< readdir options.output
  cores <- for names readCore
  -- Folders of deleted modules stay behind in the output.
  current <- filterA (\c -> exists c.path) cores
  let
    byName = Map.fromFoldable (map (\c -> Tuple c.name c) current)
    roots = map _.name (filter (\c -> elem "Proof" c.imports) current)
    reach seen todo = case uncons todo of
      Nothing -> seen
      Just { head, tail }
        | Map.member head seen -> reach seen tail
        | otherwise -> case Map.lookup head byName of
            Just c -> reach (Map.insert head c seen) (concat [ c.imports, tail ])
            Nothing -> reach seen tail
  modules <- for (reach Map.empty (options.modules <> roots)) \core -> do
    docs <- readDocs core.name
    pure { core, docs }
  pure { modules, roots }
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
