-- | Compares how random transactions can end in `Proof.Database` and in a real Postgres.
module Test.Database where

import Prelude

import Control.Parallel (parallel, sequential)
import Data.Argonaut.Decode (decodeJson, parseJson)
import Data.Array (any, concat, filter, head, length, zip)
import Data.Either (Either(..))
import Data.Foldable (for_)
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.String (Pattern(..), contains, split)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Class (liftEffect)
import Proof.Database (Isolation(..))
import Test.Database.Cases (Statement(..), cases, level)
import Test.Database.Postgres (endsIn, installed, withServer)
import Test.Process (exploring)
import Test.Report (equal, fails, holds, report, say, test)

main :: Effect Unit
main = report do
  checks <- exploring "Test.Database.Checks"
  say (checks.stdout <> checks.stderr)
  equal "Test.Database.Checks failed" 0 checks.status
  ready <- liftEffect installed
  if not ready then say "- skipped, as it needs initdb and postgres: transactions end as they can end in Postgres\n"
  else test "transactions end as they can end in Postgres" do
    all <- liftEffect cases
    Tuple real { stdout, stderr } <- sequential $ Tuple
      <$> parallel (withServer \folder -> endsIn folder all)
      <*> parallel (exploring "Test.Database.Model")
    model <- case decodeJson =<< parseJson stdout of
      Right ends -> pure (map (Set.fromFoldable :: Array String -> _) ends)
      Left _ -> fails (stdout <> stderr)
    equal "how many" (length all) (length model)
    case head (zip real model) of
      Just (Tuple inPostgres inModel) -> do
        let skew = "0;1; | ;1; => 2:2,3:3,4:4"
        holds "Postgres allows insertIfNew + delete write skew" (Set.member skew inPostgres)
        holds "model allows insertIfNew + delete write skew" (Set.member skew inModel)
      Nothing -> fails "missing regression case"
    for_ (zip all (zip real model)) \(Tuple c (Tuple inPostgres inModel)) -> do
      let
        about = level c.isolation <> " " <> show { unique: c.unique, programs: c.programs }
        serializable = c.isolation == Serializable
        conflicts = any isInsertIfNew (concat c.programs)
        times what end = length (split (Pattern what) end) - 1
        -- Of three that get in each other's way, Postgres may fail two where the model fails
        -- one: those that wait for the same row also wait for each other, and it doesn't take
        -- it back when it has decided to fail one.
        twoFail end = times "deadlock" end + (if serializable then times "serialize" end else 0) >= 2
        -- Postgres could fail another one of a deadlock, and doesn't have to fail all those
        -- that it fails to be on the safe side. For `on conflict do nothing`, Postgres takes
        -- no `SIReadLock` on a conflicting row (so write skew is possible unless another
        -- scan in the same transaction takes a coarser lock), which the model leaves out.
        mayFail end = contains (Pattern "deadlock") end || serializable && (conflicts || contains (Pattern "serialize") end)
      equal ("only in Postgres: " <> about) [] (filter (not <<< twoFail) (Set.toUnfoldable (Set.difference inPostgres inModel)))
      equal ("not in Postgres: " <> about) [] (filter (not <<< mayFail) (Set.toUnfoldable (Set.difference inModel inPostgres)))
  where
  isInsertIfNew = case _ of
    InsertIfNew _ -> true
    Savepoint body -> any isInsertIfNew body
    _ -> false
