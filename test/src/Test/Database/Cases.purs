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
  | SelectForUpdateSkipLocked Int
  | SelectForUpdateNoWait Int
  | Update Int { n :: Int }
  | UpdateById Int { n :: Int }
  | Delete Int
  | Insert Entry
  | InsertIfNew Entry
  | Upsert Entry Int
  | UpsertOnN Entry Int
  | Savepoint (Array Statement)

derive instance Generic Statement _

instance Show Statement where
  show s = genericShow s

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

regressionCases :: Array Case
regressionCases =
  [ insertIfNewWriteSkew
  , { isolation: ReadCommitted
    , unique: false
    , programs:
        [ [ SelectForUpdate 1, UpdateById 1 { n: 4 } ]
        , [ SelectForUpdateSkipLocked 1, SelectForUpdateSkipLocked 2 ]
        ]
    }
  , { isolation: RepeatableRead
    , unique: false
    , programs:
        [ [ SelectForUpdate 1, UpdateById 1 { n: 4 } ]
        , [ Select 1, SelectForUpdateNoWait 1 ]
        ]
    }
  , { isolation: Serializable
    , unique: true
    , programs:
        [ [ Upsert { id: 4, n: 4 } 1, UpsertOnN { id: 5, n: 1 } 2 ]
        , [ Select 1, Upsert { id: 1, n: 1 } 1 ]
        ]
    }
  , { isolation: ReadCommitted
    , unique: false
    , programs:
        [ [ SelectForUpdate 1, Savepoint [ SelectForUpdate 2, Insert { id: 1, n: 4 } ], UpdateById 1 { n: 4 } ]
        , [ SelectForUpdateNoWait 2, SelectForUpdateSkipLocked 1 ]
        ]
    }
  , { isolation: Serializable
    , unique: false
    , programs:
        [ [ Savepoint [ Select 1 ], Insert { id: 4, n: 4 } ]
        , [ Select 4, UpdateById 1 { n: 4 } ]
        ]
    }
  -- What Postgres refuses in a savepoint doesn't count afterwards, whatever else is wrong with it.
  , { isolation: Serializable
    , unique: false
    , programs:
        [ [ InsertIfNew { id: 5, n: 2 }, Savepoint [ UpdateById 1 { n: 2 }, Insert { id: 1, n: 2 } ] ]
        , [ Delete 2, Delete 1, SelectForUpdateSkipLocked 3 ]
        ]
    }
  , { isolation: Serializable
    , unique: false
    , programs:
        [ [ Savepoint [ SelectForUpdate 2, Insert { id: 2, n: 2 } ] ]
        , [ Update 3 { n: 2 }, SelectForUpdateSkipLocked 2 ]
        , [ Select 3, InsertIfNew { id: 3, n: 3 } ]
        ]
    }
  , { isolation: Serializable
    , unique: false
    , programs:
        [ [ SelectForUpdate 2, Delete 2 ]
        , [ Upsert { id: 2, n: 4 } 3, Savepoint [ SelectForUpdateSkipLocked 2 ] ]
        , [ SelectForUpdateSkipLocked 3 ]
        ]
    }
  , { isolation: Serializable
    , unique: false
    , programs:
        [ [ Savepoint [ SelectForUpdateSkipLocked 2, Insert { id: 3, n: 1 } ], Select 3 ]
        , [ SelectForUpdateSkipLocked 3, Savepoint [ InsertIfNew { id: 4, n: 2 } ], Savepoint [ SelectForUpdate 1, Upsert { id: 4, n: 2 } 1 ] ]
        ]
    }
  , { isolation: Serializable
    , unique: false
    , programs:
        [ [ Update 3 { n: 2 }, Savepoint [ Delete 2 ] ]
        , [ UpdateById 2 { n: 4 }, SelectForUpdateNoWait 3 ]
        ]
    }
  -- Both can only be saved if the table has an index.
  , { isolation: Serializable
    , unique: false
    , programs:
        [ [ Upsert { id: 5, n: 4 } 1, SelectForUpdateSkipLocked 1 ]
        , [ UpdateById 3 { n: 1 }, SelectForUpdateSkipLocked 1 ]
        ]
    }
  , { isolation: Serializable
    , unique: false
    , programs:
        [ [ SelectForUpdateSkipLocked 3, Savepoint [ Insert { id: 5, n: 4 }, Update 2 { n: 1 } ], Savepoint [ Delete 1 ] ]
        , [ Update 3 { n: 2 }, SelectForUpdateSkipLocked 3 ]
        ]
    }
  ]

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
    plainStatement isUnique = join $ oneOf random $
      [ Select <$> old
      , SelectForUpdate <$> old
      , SelectForUpdateSkipLocked <$> old
      , SelectForUpdateNoWait <$> old
      , Update <$> old <*> new
      , UpdateById <$> old <*> new
      , Delete <$> old
      , Insert <$> row
      , InsertIfNew <$> row
      , Upsert <$> row <*> from1 3
      ] <> if isUnique then [ UpsertOnN <$> row <*> from1 3 ] else []
    statement isUnique = do
      useSp <- chance random 15
      if useSp then do
        len <- from1 2
        Savepoint <$> sequence (replicate len (plainStatement isUnique))
      else plainStatement isUnique
  generated <- sequence $ replicate runs do
    three <- chance random 25
    isolation <- oneOf random [ ReadCommitted, RepeatableRead, Serializable ]
    isUnique <- chance random 50
    programs <- sequence (replicate (if three then 3 else 2) (from1 (if three then 2 else 3) >>= \size -> sequence (replicate size (statement isUnique))))
    pure { isolation, unique: isUnique, programs }
  pure (regressionCases <> generated)

level :: Isolation -> String
level = case _ of
  ReadCommitted -> "read committed"
  RepeatableRead -> "repeatable read"
  Serializable -> "serializable"

shown :: Array Entry -> String
shown = joinWith "," <<< sort <<< map \{ id, n } -> show id <> ":" <> show n
