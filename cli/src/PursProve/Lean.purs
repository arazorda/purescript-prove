-- | Has Lean check theorems: one cached file per theorem, checked in parallel.
module PursProve.Lean (cacheName, modelsFailed, outputFiles, prove) where

import Prelude

import Control.Parallel (parTraverse)
import Data.Argonaut.Core (stringify)
import Data.Argonaut.Decode (decodeJson, parseJson)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (any, concatMap, filter, groupAllBy, mapMaybe, null, uncons, (:))
import Data.Array.NonEmpty as NonEmpty
import Data.Either (Either(..), either)
import Data.Enum (fromEnum)
import Data.Foldable (and, fold, foldMap)
import Data.Function (on)
import Data.Maybe (Maybe(..), isJust)
import Data.Set as Set
import Data.String (Pattern(..), split, stripPrefix, trim)
import Data.String.CodeUnits (toCharArray)
import Data.String.CodeUnits as CodeUnits
import Data.String.Regex (match, replace)
import Data.String.Regex.Flags (global, noFlags)
import Data.String.Regex.Unsafe (unsafeRegex)
import Data.Traversable (traverse)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Node.Encoding (Encoding(..))
import Node.FS.Sync (exists, readTextFile, writeTextFile)
import Node.Process as Process
import PursProve.Check (Report, judge, program)
import PursProve.CoreFn (QName(..))
import PursProve.Env (Loaded)
import PursProve.Run (cliFolder, fail, joinPath, run)
import PursProve.Translate (Loc, translate)

-- | `folder` is where to keep what goes to Lean, and what comes back.
prove :: String -> Loaded -> Array Loc -> Aff Report
prove folder modules theorems = do
  models <- liftEffect (readTextFile UTF8 (joinPath [ cliFolder, "lean", "Models.lean" ]))
  toolchain <- liftEffect (trim <$> readTextFile UTF8 (joinPath [ cliFolder, "lean", "lean-toolchain" ]))
  let
    nameIn = match (unsafeRegex "^(?:@\\[.*?\\] )?(?:def|abbrev|opaque|inductive|structure) ((?:«[^»]*»|[\\w.'])+)" noFlags) >=> flip NonEmpty.index 1 >=> identity
    names = Set.fromFoldable (map (replace (unsafeRegex "[«»]" global) "") (mapMaybe nameIn (split (Pattern "\n") models)))
    -- Lean forgets these at the end of a file.
    options = filter (isJust <<< stripPrefix (Pattern "set_option")) (split (Pattern "\n") models)
    header = [ "import ps_models" ] <> options <> [ "noncomputable section" ]
    known = toolchain <> "\n" <> models
    lean = checked folder known toolchain
    inTheorem loc = do
      let own = [ loc ]
      let output = translate names modules own
      if not (null output.rejected) then
        either fail pure (judge header own output "")
      else do
        { stdout } <- lean (cacheName loc.name) [] (program header own output)
        either fail pure (judge header own output stdout)
    ordered = concatMap NonEmpty.toArray (groupAllBy (compare `on` homeOf) theorems)
  liftEffect (Process.setEnv "LEAN_PATH" folder)
  built <- lean "ps_models" [ "-o", joinPath [ folder, "ps_models.olean" ] ] models
  when (modelsFailed built) (fail built.stdout)
  fold <$> parTraverse inTheorem ordered
  where
  homeOf { name: QName home _ } = home

-- | A file name of its own for each theorem, also where files that only differ in case are
-- | the same, as on a Mac. `ps_models` has no `-`.
cacheName :: QName -> String
cacheName (QName home short) = escaped home <> "-" <> escaped short
  where
  escaped = foldMap char <<< toCharArray
  char c
    | (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '.' = CodeUnits.singleton c
    | c >= 'A' && c <= 'Z' = "_" <> CodeUnits.singleton c
    | otherwise = "_" <> show (fromEnum c) <> "_"

-- | Non-error Lean JSON diagnostics (warnings or info) don't fail `ps_models`.
modelsFailed :: { status :: Int, stdout :: String } -> Boolean
modelsFailed { status, stdout } =
  status /= 0 || case traverse (decodeJson <=< parseJson) (filter (_ /= "") (split (Pattern "\n") stdout)) of
    Left _ -> true
    Right (messages :: Array { severity :: String }) -> any (\m -> m.severity == "error") messages

-- | Output files that Lean is asked to write via CLI flags.
outputFiles :: Array String -> Array String
outputFiles xs = case uncons xs of
  Just { head: "-o", tail } -> case uncons tail of
    Just { head: path, tail: rest } -> path : outputFiles rest
    Nothing -> []
  Just { head, tail } -> case stripPrefix (Pattern "--olean=") head of
    Just path -> path : outputFiles tail
    Nothing -> outputFiles tail
  Nothing -> []

-- | What Lean says about a file. It isn't asked again as long as nothing has changed.
checked :: String -> String -> String -> String -> Array String -> String -> Aff { status :: Int, stdout :: String }
checked folder known toolchain name args text = do
  isThere <- liftEffect (exists kept)
  outputsPresent <- liftEffect (and <$> traverse exists (outputFiles args))
  before <- if isThere && outputsPresent then liftEffect (readTextFile UTF8 kept) else pure ""
  case decodeJson =<< parseJson before of
    Right ({ asked, status, stdout } :: { asked :: String, status :: Int, stdout :: String }) | asked == question -> pure { status, stdout }
    _ -> do
      liftEffect (writeTextFile UTF8 file text)
      -- Lean's version is pinned, because its automation changes between releases.
      { status, stdout, stderr } <- run "elan" ([ "run", "--install", toolchain, "lean", "--json", "-DmaxErrors=0", "--root", folder ] <> args <> [ file ])
      when (status /= 0 && stdout == "") (fail ("Lean didn't run\n" <> stderr))
      liftEffect (writeTextFile UTF8 kept (stringify (encodeJson { asked: question, status, stdout })))
      pure { status, stdout }
  where
  question = known <> text
  file = joinPath [ folder, name <> ".lean" ]
  kept = joinPath [ folder, name <> ".json" ]
