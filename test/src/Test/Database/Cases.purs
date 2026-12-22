-- | Random transactions that run at the same time.
module Test.Database.Cases (Case, Entry, Statement(..), cases, insertIfNewWriteSkew, level, shown, start) where

import Prelude

import Data.Array (replicate, sort)
import Data.Generic.Rep (class Generic)
import Data.Show.Generic (genericShow)
import Data.String (joinWith)
import Data.Traversable (sequence)
import Effect (Effect)
import Proof.Database (Isolation(..))
import Test.Random (below, chance, newRandom, oneOf)
import Test.Report (setting)

type Entry = { id :: Int, n :: Int }

-- | On the rows that have this `n`, unless it says something else.
data Statement
  = Select Int
  | SelectForUpdate Int
  | Update Int { n :: Int }
  | UpdateById Int { n :: Int }
  | Delete Int
  | Insert Entry
  | InsertIfNew Entry

derive instance Generic Statement _

instance Show Statement where
  show = genericShow

-- | The key is always unique, and `n` only if it says so.
type Case = { isolation :: Isolation, unique :: Boolean, programs :: Array (Array Statement) }

start :: Array Entry
start = [ { id: 1, n: 1 }, { id: 2, n: 2 }, { id: 3, n: 3 } ]

-- | `ON CONFLICT DO NOTHING` does not take an `SIReadLock` in Postgres, so both can commit.
insertIfNewWriteSkew :: Case
insertIfNewWriteSkew =
  { isolation: Serializable
  , unique: false
  , programs:
      [ [ InsertIfNew { id: 1, n: 1 }, Insert { id: 4, n: 4 } ]
      , [ Select 4, Delete 1 ]
      ]
  }

-- | The same ones each time, unless RUNS or SEED say something else.
cases :: Effect (Array Case)
cases = do
  random <- newRandom =<< setting "SEED" 1
  runs <- setting "RUNS" 120
  let
    from1 n = (1 + _) <$> below random n
    old = from1 3
    new = { n: _ } <$> from1 4
    row = { id: _, n: _ } <$> from1 5 <*> from1 4
    statement = join $ oneOf random
      [ Select <$> old
      , Select <$> old
      , SelectForUpdate <$> old
      , Update <$> old <*> new
      , Update <$> old <*> new
      , UpdateById <$> old <*> new
      , Delete <$> old
      , Insert <$> row
      , InsertIfNew <$> row
      , InsertIfNew <$> row
      ]
  generated <- sequence $ replicate runs do
    three <- chance random 25
    { isolation: _, unique: _, programs: _ }
      <$> oneOf random [ ReadCommitted, RepeatableRead, Serializable ]
      <*> chance random 50
      <*> sequence (replicate (if three then 3 else 2) (from1 (if three then 2 else 3) >>= \size -> sequence (replicate size statement)))
  pure ([ insertIfNewWriteSkew ] <> generated)

level :: Isolation -> String
level = case _ of
  ReadCommitted -> "read committed"
  RepeatableRead -> "repeatable read"
  Serializable -> "serializable"

shown :: Array Entry -> String
shown = joinWith "," <<< sort <<< map \{ id, n } -> show id <> ":" <> show n
