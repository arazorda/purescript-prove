-- | A database for an `EveryOrder` that does what Turso does with batches: lists of statements that
-- | are sent in one request, where all of it happens or nothing. The tests compare it with `sqld`,
-- | the server of libSQL.
module Proof.Turso
  ( Batch
  , TableConstraint
  , Database
  , Query
  , Table
  , Violation(..)
  , batch
  , check
  , delete
  , deleteFrom
  , from
  , insert
  , insertFrom
  , insertIfNew
  , insertIfNewFrom
  , mayLoseAnswers
  , newDatabase
  , references
  , referencesMaybe
  , rows
  , select
  , table
  , unique
  , uniqueMaybe
  , update
  , updateFrom
  ) where

import Prelude

import Data.Array (all, any, filter, find, foldM, head, length, mapMaybe, mapWithIndex, nub, reverse, snoc)
import Data.Either (Either(..), either)
import Data.Foldable (for_)
import Data.Maybe (Maybe(..), isJust, maybe)
import Data.Ord (abs)
import Data.Traversable (sequence)
import Effect (Effect)
import Effect.Aff (Aff, effectCanceler, makeAff)
import Effect.Class (liftEffect)
import Effect.Exception (error, throw)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Network (later, onCrash, resumeHere)

newtype Database = Database
  { losesAnswers :: Boolean
  -- Runs something outside of any process, so that it goes on when one crashes.
  , outside :: Effect Unit -> Effect Unit
  }

-- | Rows are in the order they were inserted in.
newtype Table row = Table
  { rows :: Ref (Array row)
  , checks :: Array { name :: String, holds :: row -> Boolean }
  -- In the order they are looked at.
  , uniques :: Array { name :: String, same :: row -> row -> Boolean }
  -- Whether each foreign key is fine that points from here or to here.
  , references :: Ref (Array (Effect Boolean))
  }

data TableConstraint row
  = IsChecked { name :: String, holds :: row -> Boolean }
  | IsUnique { name :: String, same :: row -> row -> Boolean }
  | Refers { fine :: Array row -> Effect Boolean, toldBy :: Effect Boolean -> Effect Unit }

-- | The constraint that failed, with what SQLite says after `constraint failed:`. For a foreign key
-- | it doesn't say which one.
data Violation = Check String | Unique String | ForeignKey

derive instance Eq Violation
derive instance Ord Violation

instance Show Violation where
  show = case _ of
    Check name -> "(Check " <> show name <> ")"
    Unique name -> "(Unique " <> show name <> ")"
    ForeignKey -> "ForeignKey"

-- | `CHECK`. The name is the one after `CONSTRAINT`, or without that the SQL in the parentheses.
check :: forall row. String -> (row -> Boolean) -> TableConstraint row
check name holds = IsChecked { name, holds }

-- | `UNIQUE` or `PRIMARY KEY`. The name has the table and column, such as `"orders.id"`, or
-- | `"lines.order, lines.item"` if there are more.
unique :: forall row a. Eq a => String -> (row -> a) -> TableConstraint row
unique name f = IsUnique { name, same: \a b -> f a == f b }

-- | The same for what can be `NULL`, which any number of rows may have.
uniqueMaybe :: forall row a. Eq a => String -> (row -> Maybe a) -> TableConstraint row
uniqueMaybe name f = IsUnique { name, same: \a b -> isJust (f a) && f a == f b }

-- | `REFERENCES`. There always has to be a row with this in the other table, where it has to be
-- | unique.
references :: forall row other a. Eq a => (row -> a) -> Table other -> (other -> a) -> TableConstraint row
references f = referencesMaybe (Just <<< f)

-- | The same for what can be `NULL`, which refers to nothing.
referencesMaybe :: forall row other a. Eq a => (row -> Maybe a) -> Table other -> (other -> a) -> TableConstraint row
referencesMaybe f (Table other) key = Refers
  { fine: \here -> Ref.read other.rows <#> \there -> all (\a -> any (\b -> key b == a) there) (mapMaybe f here)
  , toldBy: \fine -> Ref.modify_ (_ `snoc` fine) other.references
  }

-- | A database of its own. Make it outside of any `Process` (at the top of an `EveryOrder`),
-- | because it keeps the place where it was made to run requests that outlive a crashing process.
newDatabase :: Aff Database
newDatabase = liftEffect (Database <<< { losesAnswers: false, outside: _ } <$> resumeHere)

-- | The same database over a network that loses things. At any time, a batch may fail because no
-- | answer comes. It may then have happened or not, or still happen later. That is also so when its
-- | process crashes.
mayLoseAnswers :: Database -> Database
mayLoseAnswers (Database db) = Database db { losesAnswers = true }

-- | A table, and what is in it at the start. The constraints go in the order that they have in
-- | `CREATE TABLE`, except that an `INTEGER PRIMARY KEY` goes last: if a row breaks several of the
-- | unique ones, SQLite names that one, and otherwise the last.
table :: forall row. Database -> Array (TableConstraint row) -> Array row -> Aff (Table row)
table _ constraints start = liftEffect do
  own <- Ref.new []
  told <- Ref.new []
  let
    t = Table
      { rows: own
      , references: told
      , checks: constraints # mapMaybe case _ of
          IsChecked c -> Just c
          _ -> Nothing
      , uniques: reverse constraints # mapMaybe case _ of
          IsUnique u -> Just u
          _ -> Nothing
      }
  for_ constraints case _ of
    Refers { fine, toldBy } -> do
      let isFine = Ref.read own >>= fine
      toldBy isFine
      Ref.modify_ (_ `snoc` isFine) told
    _ -> pure unit
  let Batch fill = insertFrom t (pure start)
  Ref.new (pure unit) >>= fill >>= case _ of
    Left violation -> throw ("a table can't start with these rows: " <> show violation)
    Right _ -> pure t

-- | What is committed.
rows :: forall row. Table row -> Effect (Array row)
rows (Table t) = Ref.read t.rows

-- | What a statement reads before it does something, as with a subquery. Combine several with `<$>`
-- | and `<*>`, or `ado`.
newtype Query a = Query (Effect a)

derive newtype instance Functor Query
derive newtype instance Apply Query
derive newtype instance Applicative Query

-- | All rows of a table.
from :: forall row. Table row -> Query (Array row)
from = Query <<< rows

-- | Statements, one after another. Each sees what those before it did. There can't be any code in
-- | between that looks at what came out, as they are all sent at once. So this isn't a `Monad`.
-- |
-- | Gets what undoes the ones before, to add to that.
newtype Batch a = Batch (Ref (Effect Unit) -> Effect (Either Violation a))

instance Functor Batch where
  map f (Batch run) = Batch (map (map f) <<< run)

instance Apply Batch where
  apply (Batch first) (Batch second) = Batch \undo -> first undo >>= case _ of
    Left violation -> pure (Left violation)
    Right f -> map f <$> second undo

instance Applicative Batch where
  pure a = Batch \_ -> pure (Right a)

-- | Does all of it or nothing, in one step. Fails with the first constraint that doesn't hold. The
-- | name is for showing an order.
-- |
-- | In your application, this has to be a batch with a mode, or in a transaction. Without, a batch of
-- | `@tursodatabase/serverless` keeps what came before the statement that failed.
batch :: forall a. Database -> String -> Batch a -> Aff (Either Violation a)
batch (Database db) name (Batch run) = makeAff \done ->
  if db.losesAnswers then overNetwork (done <<< Right) (done (Left (error ("no answer to " <> name))))
  else effectCanceler <$> later name (happen >>= done <<< Right)
  where
  happen = do
    undo <- Ref.new (pure unit)
    result <- run undo
    case result of
      Left _ -> join (Ref.read undo)
      Right _ -> pure unit
    pure result

  overNetwork answered unanswered = do
    resume <- resumeHere
    waiting <- Ref.new true
    happened <- Ref.new false
    -- What takes back each thing that may still come.
    arrival <- Ref.new (pure unit)
    loss <- Ref.new (pure unit)
    answer <- Ref.new (pure unit)
    let
      takeBack = join <<< Ref.read
      -- If somebody still waits, it makes no difference whether it is lost or only late.
      giveUp = do
        Ref.write false waiting
        unlessM (Ref.read happened) $ db.outside do
          later (name <> " gets lost") (takeBack arrival) >>= flip Ref.write loss
    forget <- onCrash giveUp
    silence <- later (name <> " gets no answer") (takeBack answer *> forget *> giveUp *> unanswered)
    db.outside do
      arrives <- later name do
        takeBack loss
        Ref.write true happened
        result <- happen
        whenM (Ref.read waiting) $ resume do
          later (name <> " gets an answer") (silence *> forget *> answered result) >>= flip Ref.write answer
      Ref.write arrives arrival
    pure (effectCanceler (silence *> takeBack answer *> forget *> giveUp))

-- | Reads something, in the state that the batch is in by then.
select :: forall a. Query a -> Batch a
select (Query read) = Batch \_ -> Right <$> read

-- | How many rows there were, as for all of these.
insert :: forall row. Table row -> row -> Batch Int
insert t row = insertFrom t (pure [ row ])

-- | `INSERT ... ON CONFLICT DO NOTHING`. This is only about what is unique. The batch still fails if
-- | another constraint doesn't hold.
insertIfNew :: forall row. Table row -> row -> Batch Int
insertIfNew t row = insertIfNewFrom t (pure [ row ])

-- | `INSERT ... SELECT`, in this order.
insertFrom :: forall row. Table row -> Query (Array row) -> Batch Int
insertFrom t query = change query t \new before ->
  Right (counted before <$> foldM (\now row -> maybe (Right (snoc now row)) Left (broken t now row)) before new)

insertIfNewFrom :: forall row. Table row -> Query (Array row) -> Batch Int
insertIfNewFrom t query = change query t \new before ->
  Right (counted before <$> foldM add before new)
  where
  add now row = case broken t now row of
    Nothing -> Right (snoc now row)
    Just (Unique _) -> Right now
    Just other -> Left other

-- | `UPDATE ... WHERE`.
update :: forall row. Table row -> (row -> Boolean) -> (row -> row) -> Batch Int
update t wanted f = updateFrom (pure unit) t (const wanted) (const f)

-- | The same with subqueries, which are read before any row changes. In SQLite, a subquery in `SET`
-- | that is about both the row and its own table sees the rows that have changed already.
-- |
-- | If several rows change, it can depend on the first one whether another is in the way, and SQLite
-- | doesn't promise an order. A check that gets there fails.
updateFrom :: forall a row. Query a -> Table row -> (a -> row -> Boolean) -> (a -> row -> row) -> Batch Int
updateFrom query t@(Table { uniques }) wanted f = change query t \a before ->
  let
    all' = before # mapWithIndex \nth old -> if wanted a old then { nth, old, new: f a old, isWanted: true } else { nth, old, new: old, isWanted: false }
    changing = filter _.isWanted all'
    others row = filter (\other -> other.nth /= row.nth) all'
    takesPlace row = others row # any \other -> uniques # any \u -> u.same row.new other.old && not (u.same other.new other.old)
    first row = broken t (map _.old (others row)) row.new
    after done row = broken t (map (\other -> if other.nth == done.nth then other.new else other.old) (others row)) row.new
    violations = nub do
      row <- changing
      case first row of
        Just violation -> [ violation ]
        Nothing -> mapMaybe (after row) (filter (\other -> other.nth /= row.nth) changing)
  in
    if any takesPlace changing || length violations > 1 then Left "it depends on which row this update changes first, and SQLite doesn't promise an order"
    else Right case head violations of
      Just violation -> Left violation
      Nothing -> Right { now: map _.new all', count: length changing }

-- | `DELETE ... WHERE`.
delete :: forall row. Table row -> (row -> Boolean) -> Batch Int
delete t wanted = deleteFrom (pure unit) t (const wanted)

-- | The same with subqueries, which are read before any row is gone.
deleteFrom :: forall a row. Query a -> Table row -> (a -> row -> Boolean) -> Batch Int
deleteFrom query t wanted = change query t \a before ->
  Right (Right (counted before (filter (not <<< wanted a) before)))

counted :: forall row. Array row -> Array row -> { now :: Array row, count :: Int }
counted before now = { now, count: abs (length now - length before) }

-- | The first thing that is wrong with a row next to these others.
broken :: forall row. Table row -> Array row -> row -> Maybe Violation
broken (Table { checks, uniques }) others row = case find (\c -> not (c.holds row)) checks of
  Just { name } -> Just (Check name)
  Nothing -> Unique <<< _.name <$> find (\u -> any (u.same row) others) uniques

-- | What a statement makes of the rows in a table, and how many it was about. On the outside is why
-- | nobody can tell, which stops the check. It looks at foreign keys once it is done with all rows.
change :: forall a row. Query a -> Table row -> (a -> Array row -> Either String (Either Violation { now :: Array row, count :: Int })) -> Batch Int
change (Query query) (Table t) f = Batch \undo -> do
  a <- query
  before <- Ref.read t.rows
  f a before # either throw case _ of
    Left violation -> pure (Left violation)
    Right { count: 0 } -> pure (Right 0)
    Right { now, count } -> do
      Ref.modify_ (Ref.write before t.rows *> _) undo
      Ref.write now t.rows
      fine <- sequence =<< Ref.read t.references
      pure (if all identity fine then Right count else Left ForeignKey)
