-- | Compares how random batches can end in `Proof.Turso` and in `sqld`, the server of libSQL.
module Test.Turso where

import Prelude

import Control.Parallel (parallel, sequential)
import Data.Argonaut.Decode (decodeJson, parseJson)
import Data.Array (length, zip)
import Data.Either (Either(..))
import Data.Foldable (for_)
import Data.Set as Set
import Data.Traversable (for)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Class (liftEffect)
import Test.Process (exploring)
import Test.Report (equal, fails, holds, report, say, test)
import Test.Turso.Cases (cases)
import Test.Turso.Sqld (allAtOnce, endsIn, installed, withServer)

main :: Effect Unit
main = report do
  checks <- exploring "Test.Turso.Checks"
  say (checks.stdout <> checks.stderr)
  equal "Test.Turso.Checks failed" 0 checks.status
  ready <- liftEffect installed
  if not ready then say "- skipped, as it needs sqld: batches end as they end in Turso\n"
  else test "batches end as they end in Turso" do
    all <- liftEffect cases
    Tuple real { stdout, stderr } <- sequential $ Tuple
      <$> parallel (withServer \url -> for all \c -> { ends: _, atOnce: _ } <$> endsIn url c <*> allAtOnce url c)
      <*> parallel (exploring "Test.Turso.Model")
    model <- case decodeJson =<< parseJson stdout of
      Right ends -> pure (map (Set.fromFoldable :: Array String -> _) ends)
      Left _ -> fails (stdout <> stderr)
    equal "how many" (length all) (length model)
    for_ (zip all (zip real model)) \(Tuple c (Tuple inTurso inModel)) -> do
      equal (show c) inTurso.ends inModel
      holds (show c <> "\nends like this at once: " <> inTurso.atOnce) (Set.member inTurso.atOnce inModel)
