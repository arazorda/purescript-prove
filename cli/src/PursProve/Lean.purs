-- | Has Lean check theorems: one file for each of their modules, all at the same time.
module PursProve.Lean (prove) where

import Prelude

import Control.Parallel (parTraverse)
import Data.Argonaut.Core (stringify)
import Data.Argonaut.Decode (decodeJson, parseJson)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (filter, groupAllBy, mapMaybe)
import Data.Array.NonEmpty as NonEmpty
import Data.Either (Either(..), either)
import Data.Foldable (fold)
import Data.Function (on)
import Data.Maybe (isJust)
import Data.Set as Set
import Data.String (Pattern(..), joinWith, split, stripPrefix, trim)
import Data.String.Regex (match, replace)
import Data.String.Regex.Flags (global, noFlags)
import Data.String.Regex.Unsafe (unsafeRegex)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Node.Encoding (Encoding(..))
import Node.FS.Sync (exists, readTextFile, writeTextFile)
import Node.Process as Process
import PursProve.Check (Report, judge, program)
import PursProve.CoreFn (QName(..))
import PursProve.Env (Loaded)
import PursProve.Run (fail, packageRoot, run)
import PursProve.Translate (Loc, translate)

-- | `folder` is where to keep what goes to Lean, and what comes back.
prove :: String -> Loaded -> Array Loc -> Aff Report
prove folder modules theorems = do
  root <- liftEffect packageRoot
  models <- liftEffect (readTextFile UTF8 (root <> "/lean/Models.lean"))
  toolchain <- liftEffect (trim <$> readTextFile UTF8 (root <> "/lean-toolchain"))
  let
    nameIn = match (unsafeRegex "^(?:@\\[.*?\\] )?(?:def|abbrev|opaque|inductive|structure) ((?:«[^»]*»|[\\w.'])+)" noFlags) >=> flip NonEmpty.index 1 >=> identity
    names = Set.fromFoldable (map (replace (unsafeRegex "[«»]" global) "") (mapMaybe nameIn (split (Pattern "\n") models)))
    -- Lean forgets these at the end of a file.
    options = filter (isJust <<< stripPrefix (Pattern "set_option")) (split (Pattern "\n") models)
    header = [ "import ps_models" ] <> options <> [ "noncomputable section" ]
    known = toolchain <> "\n" <> models
    lean = checked folder known toolchain
    inModule group = do
      let own = NonEmpty.toArray group
      let output = translate names modules own
      stdout <- lean (homeOf (NonEmpty.head group)) [] (program header own output)
      either fail pure (judge header own output stdout)
  liftEffect (Process.setEnv "LEAN_PATH" folder)
  broken <- lean "ps_models" [ "-o", folder <> "/ps_models.olean" ] models
  when (broken /= "") (fail broken)
  fold <$> parTraverse inModule (groupAllBy (compare `on` homeOf) theorems)
  where
  homeOf { name: QName home _ } = home

-- | What Lean says about a file. It isn't asked again as long as nothing has changed.
checked :: String -> String -> String -> String -> Array String -> String -> Aff String
checked folder known toolchain name args text = do
  isThere <- liftEffect (exists kept)
  before <- if isThere then liftEffect (readTextFile UTF8 kept) else pure ""
  case decodeJson =<< parseJson before of
    Right ({ asked, stdout } :: { asked :: String, stdout :: String }) | asked == question -> pure stdout
    _ -> do
      liftEffect (writeTextFile UTF8 file text)
      -- Lean's version is pinned, because its automation changes between releases.
      { status, stdout, stderr } <- run "elan" ([ "run", "--install", toolchain, "lean", "--json", "-DmaxErrors=0", "--root", folder ] <> args <> [ file ])
      when (status /= 0 && stdout == "") (fail ("Lean didn't run\n" <> stderr))
      liftEffect (writeTextFile UTF8 kept (stringify (encodeJson { asked: question, stdout })))
      pure stdout
  where
  question = known <> text
  file = joinWith "/" [ folder, name <> ".lean" ]
  kept = joinWith "/" [ folder, name <> ".json" ]
