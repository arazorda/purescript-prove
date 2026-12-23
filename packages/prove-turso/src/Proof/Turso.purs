-- | A database for an `EveryOrder` that does what Turso does with batches: lists of statements that
-- | are sent in one request, where all of it happens or nothing. The tests compare it with `sqld`,
-- | the server of libSQL.
module Proof.Turso
  ( Batch
  , Database
  , DeleteAction(..)
  , Query
  , Table
  , TableConstraint
  , Violation(..)
  , batch
  , check
  , delete
  , deleteFrom
  , deleteFromReturning
  , deleteReturning
  , from
  , insert
  , insertFrom
  , insertFromReturning
  , insertIfNew
  , insertIfNewFrom
  , insertIfNewFromReturning
  , insertIfNewReturning
  , insertReturning
  , mayLoseAnswers
  , newDatabase
  , onDeleteCascade
  , onDeleteCascadeMaybe
  , onDeleteSetNull
  , references
  , referencesMaybe
  , referencesOnDelete
  , rows
  , select
  , table
  , unique
  , uniqueMaybe
  , update
  , updateFrom
  , updateFromReturning
  , updateReturning
  , upsert
  , upsertFrom
  , upsertFromReturning
  , upsertReturning
  ) where

import Prelude

import Data.Array (all, any, deleteAt, filter, find, findIndex, foldM, head, index, length, mapMaybe, mapWithIndex, nub, null, partition, reverse, snoc, updateAt, (:))
import Data.Either (Either(..), either)
import Data.Foldable (for_)
import Data.Maybe (isNothing, Maybe(..), fromMaybe, isJust, maybe)
import Data.Traversable (sequence)
import Effect (Effect)
import Effect.Aff (Aff, effectCanceler, makeAff)
import Effect.Class (liftEffect)
import Effect.Exception (error, throw)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Network (later, onCrash, outside, resumeHere)

newtype Database = Database
  { losesAnswers :: Boolean }

type DeleteHandler row = Array row -> Ref (Effect Unit) -> Ref (Array (Effect Boolean)) -> Effect (Either Violation Unit)

-- | Rows are in the order they were inserted in.
newtype Table row = Table
  { rows :: Ref (Array row)
  , checks :: Array { name :: String, holds :: row -> Boolean }
  -- In the order they are looked at.
  , uniques :: Array { name :: String, same :: row -> row -> Boolean }
  -- Whether each foreign key is fine that points from here or to here.
  , references :: Ref (Array (Effect Boolean))
  -- Foreign-key delete actions (`ON DELETE CASCADE` / `ON DELETE SET NULL`) pointing to this table.
  -- SQLite starts with the one that was declared last.
  , onDeletes :: Ref (Array (DeleteHandler row))
  }

-- | What happens to referencing rows when a referenced row is deleted.
data DeleteAction row
  = Restrict
  | Cascade
  | SetNull (row -> row)

data TableConstraint row
  = IsChecked { name :: String, holds :: row -> Boolean }
  | IsUnique { name :: String, same :: row -> row -> Boolean }
  | Refers
      { fine :: Array row -> Effect Boolean
      , toldBy :: Effect Boolean -> Effect Unit
      , onParentDelete :: Table row -> Effect Unit
      }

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
-- | unique. Defaults to `Restrict` on delete.
references :: forall row other a. Eq a => (row -> a) -> Table other -> (other -> a) -> TableConstraint row
references f = referencesMaybe (Just <<< f)

-- | The same for what can be `NULL`, which refers to nothing. Defaults to `Restrict` on delete.
referencesMaybe :: forall row other a. Eq a => (row -> Maybe a) -> Table other -> (other -> a) -> TableConstraint row
referencesMaybe = referencesOnDelete Restrict

-- | `REFERENCES ... ON DELETE CASCADE` for a non-nullable foreign key.
onDeleteCascade :: forall row other a. Eq a => (row -> a) -> Table other -> (other -> a) -> TableConstraint row
onDeleteCascade f = referencesOnDelete Cascade (Just <<< f)

-- | `REFERENCES ... ON DELETE CASCADE` for a nullable foreign key.
onDeleteCascadeMaybe :: forall row other a. Eq a => (row -> Maybe a) -> Table other -> (other -> a) -> TableConstraint row
onDeleteCascadeMaybe = referencesOnDelete Cascade

-- | `REFERENCES ... ON DELETE SET NULL` for a nullable foreign key, given how to clear the column.
onDeleteSetNull :: forall row other a. Eq a => (row -> Maybe a) -> (row -> row) -> Table other -> (other -> a) -> TableConstraint row
onDeleteSetNull f clear = referencesOnDelete (SetNull clear) f

-- | `REFERENCES ... ON DELETE <action>`.
referencesOnDelete :: forall row other a. Eq a => DeleteAction row -> (row -> Maybe a) -> Table other -> (other -> a) -> TableConstraint row
referencesOnDelete action f (Table other) key = Refers
  { fine: \here -> Ref.read other.rows <#> \there -> all (\a -> any (\b -> key b == a) there) (mapMaybe f here)
  , toldBy: \fine -> Ref.modify_ (_ `snoc` fine) other.references
  , onParentDelete: \childTable@(Table child) -> case action of
      Restrict -> pure unit
      Cascade ->
        let
          handler :: DeleteHandler other
          handler deletedParents undo extraChecks = do
            cBefore <- Ref.read child.rows
            let
              matches c = maybe false (\fk -> any (\p -> key p == fk) deletedParents) (f c)
              { yes: cDeleted, no: cKept } = partition matches cBefore
            if null cDeleted then pure (Right unit)
            else do
              Ref.modify_ (Ref.write cBefore child.rows *> _) undo
              Ref.write cKept child.rows
              cRefs <- Ref.read child.references
              Ref.modify_ (_ <> cRefs) extraChecks
              cHandlers <- Ref.read child.onDeletes
              runDeleteHandlers cHandlers cDeleted undo extraChecks
        in
          Ref.modify_ (handler : _) other.onDeletes
      SetNull clear ->
        let
          handler :: DeleteHandler other
          handler deletedParents undo extraChecks = do
            cBefore <- Ref.read child.rows
            let matches c = maybe false (\fk -> any (\p -> key p == fk) deletedParents) (f c)
            case computeUpdate childTable (const matches) (const clear) unit cBefore of
              Left err -> throw err
              Right (Left violation) -> pure (Left violation)
              Right (Right { touched: false }) -> pure (Right unit)
              Right (Right { now: cAfter }) -> do
                Ref.modify_ (Ref.write cBefore child.rows *> _) undo
                Ref.write cAfter child.rows
                cRefs <- Ref.read child.references
                Ref.modify_ (_ <> cRefs) extraChecks
                pure (Right unit)
        in
          Ref.modify_ (handler : _) other.onDeletes
  }

runDeleteHandlers :: forall row. Array (DeleteHandler row) -> Array row -> Ref (Effect Unit) -> Ref (Array (Effect Boolean)) -> Effect (Either Violation Unit)
runDeleteHandlers handlers deleted undo extraChecks = foldM step (Right unit) handlers
  where
  step (Left v) _ = pure (Left v)
  step (Right _) h = h deleted undo extraChecks

-- | Transport settings for batches. Tables own their rows and can be used
-- | through different transports. Requests that outlive a crashing process always run outside any `Process`.
newDatabase :: Aff Database
newDatabase = pure (Database { losesAnswers: false })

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
  deletes <- Ref.new []
  let
    t = Table
      { rows: own
      , references: told
      , onDeletes: deletes
      , checks: constraints # mapMaybe case _ of
          IsChecked c -> Just c
          _ -> Nothing
      , uniques: reverse constraints # mapMaybe case _ of
          IsUnique u -> Just u
          _ -> Nothing
      }
  for_ constraints case _ of
    Refers { fine, toldBy, onParentDelete } -> do
      let isFine = Ref.read own >>= fine
      toldBy isFine
      Ref.modify_ (_ `snoc` isFine) told
      onParentDelete t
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

-- | All rows of a table. In real SQLite row order is unspecified without `ORDER BY`, so sort
-- | explicitly (e.g. `Data.Array.sortWith`) before taking `head` or `last`.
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
      giveUp = whenM (Ref.read waiting) do
        Ref.write false waiting
        unlessM (Ref.read happened) $ outside do
          later (name <> " gets lost") (takeBack arrival) >>= flip Ref.write loss
    forget <- onCrash giveUp
    silence <- later (name <> " gets no answer") (takeBack answer *> forget *> giveUp *> unanswered)
    outside do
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

-- | `INSERT ... RETURNING *`.
insertReturning :: forall row. Table row -> row -> Batch row
insertReturning t row = row <$ insert t row

-- | `INSERT ... ON CONFLICT DO NOTHING`. This is only about what is unique. The batch still fails if
-- | another constraint doesn't hold.
insertIfNew :: forall row. Table row -> row -> Batch Int
insertIfNew t row = insertIfNewFrom t (pure [ row ])

-- | `INSERT ... ON CONFLICT DO NOTHING RETURNING *`. Returns `Just row` if inserted, or `Nothing`
-- | if skipped due to a unique conflict.
insertIfNewReturning :: forall row. Table row -> row -> Batch (Maybe row)
insertIfNewReturning t row = head <$> insertIfNewFromReturning t (pure [ row ])

-- | `INSERT ... SELECT`, in this order.
insertFrom :: forall row. Table row -> Query (Array row) -> Batch Int
insertFrom t query = length <$> insertFromReturning t query

-- | `INSERT ... SELECT ... RETURNING *`, in this order.
insertFromReturning :: forall row. Table row -> Query (Array row) -> Batch (Array row)
insertFromReturning t query = change query t \new before ->
  Right ((\now -> { now, touched: not (null new), result: new }) <$> foldM (\now row -> maybe (Right (snoc now row)) Left (broken t now row)) before new)

-- | `INSERT ... SELECT ... ON CONFLICT DO NOTHING`.
insertIfNewFrom :: forall row. Table row -> Query (Array row) -> Batch Int
insertIfNewFrom t query = length <$> insertIfNewFromReturning t query

-- | `INSERT ... SELECT ... ON CONFLICT DO NOTHING RETURNING *`, returning only the inserted rows.
insertIfNewFromReturning :: forall row. Table row -> Query (Array row) -> Batch (Array row)
insertIfNewFromReturning t query = change query t \new before ->
  Right ((\{ now, inserted } -> { now, touched: not (null inserted), result: inserted }) <$> foldM add { now: before, inserted: [] } new)
  where
  add { now, inserted } row = case broken t now row of
    Nothing -> Right { now: snoc now row, inserted: snoc inserted row }
    Just (Unique _) -> Right { now, inserted }
    Just other -> Left other

-- | `INSERT ... ON CONFLICT (<target>) DO UPDATE`, where `target` is the name of a `unique`
-- | or `uniqueMaybe` constraint on the table.
upsert :: forall row. Table row -> String -> row -> (row -> row) -> Batch Int
upsert t target row f = upsertFrom t target (pure [ row ]) (\old _ -> f old)

-- | `INSERT ... ON CONFLICT (<target>) DO UPDATE ... RETURNING *`, returning the inserted or
-- | updated row.
upsertReturning :: forall row. Table row -> String -> row -> (row -> row) -> Batch row
upsertReturning t target row f = fromMaybe row <<< head <$> upsertFromReturning t target (pure [ row ]) (\old _ -> f old)

-- | `INSERT ... SELECT ... ON CONFLICT (<target>) DO UPDATE`, where the update function
-- | receives the existing conflicting row and the incoming (`excluded`) row.
upsertFrom :: forall row. Table row -> String -> Query (Array row) -> (row -> row -> row) -> Batch Int
upsertFrom t target query f = length <$> upsertFromReturning t target query f

-- | `INSERT ... SELECT ... ON CONFLICT (<target>) DO UPDATE ... RETURNING *`, returning each
-- | inserted or updated row in statement order.
upsertFromReturning :: forall row. Table row -> String -> Query (Array row) -> (row -> row -> row) -> Batch (Array row)
upsertFromReturning t@(Table { checks, uniques }) target query f = case find (\u -> u.name == target) uniques of
  Nothing -> Batch \_ -> throw ("ON CONFLICT clause does not match any PRIMARY KEY or UNIQUE constraint: " <> target)
  Just arbiter -> change query t \incoming before ->
    Right ((\{ now, affected } -> { now, touched: not (null affected), result: affected }) <$> foldM step { now: before, affected: [] } incoming)
    where
    others = filter (\u -> u.name /= target) uniques
    step { now, affected } row =
      case find (\c -> not (c.holds row)) checks of
        Just { name } -> Left (Check name)
        Nothing -> case findIndex (arbiter.same row) now of
          Just idx -> case index now idx of
            Nothing -> Left (Unique target)
            Just old ->
              let
                updated = f old row
                rest = fromMaybe now (deleteAt idx now)
              in
                case broken t rest updated of
                  Just violation -> Left violation
                  Nothing -> Right { now: fromMaybe now (updateAt idx updated now), affected: snoc affected updated }
          Nothing -> case find (\u -> any (u.same row) now) others of
            Just { name } -> Left (Unique name)
            Nothing -> Right { now: snoc now row, affected: snoc affected row }

-- | `UPDATE ... WHERE`.
update :: forall row. Table row -> (row -> Boolean) -> (row -> row) -> Batch Int
update t wanted f = updateFrom (pure unit) t (const wanted) (const f)

-- | `UPDATE ... WHERE ... RETURNING *`, returning the updated rows.
updateReturning :: forall row. Table row -> (row -> Boolean) -> (row -> row) -> Batch (Array row)
updateReturning t wanted f = updateFromReturning (pure unit) t (const wanted) (const f)

-- | The same with subqueries, which are read before any row changes. In SQLite, a subquery in `SET`
-- | that is about both the row and its own table sees the rows that have changed already.
-- |
-- | If several rows change, it can depend on the first one whether another is in the way, and SQLite
-- | doesn't promise an order. A check that gets there fails.
updateFrom :: forall a row. Query a -> Table row -> (a -> row -> Boolean) -> (a -> row -> row) -> Batch Int
updateFrom query t wanted f = length <$> updateFromReturning query t wanted f

-- | `UPDATE ... WHERE ... RETURNING *` with subqueries.
updateFromReturning :: forall a row. Query a -> Table row -> (a -> row -> Boolean) -> (a -> row -> row) -> Batch (Array row)
updateFromReturning query t wanted f = change query t (computeUpdate t wanted f)

computeUpdate :: forall a row. Table row -> (a -> row -> Boolean) -> (a -> row -> row) -> a -> Array row -> Either String (Either Violation { now :: Array row, touched :: Boolean, result :: Array row })
computeUpdate t@(Table { uniques, checks }) wanted f a before =
  let
    all' = before # mapWithIndex \nth old -> if wanted a old then { nth, old, new: f a old, isWanted: true } else { nth, old, new: old, isWanted: false }
    changing = filter _.isWanted all'
    -- If an existing conflict can disappear, the result depends on order.
    -- Otherwise each unique constraint only needs its original conflict
    -- flag and a comparison with the one new row that could precede it.
    takesPlace row = all' # any \other -> other.nth /= row.nth && any (\u -> u.same row.new other.old && not (u.same other.new other.old)) uniques
    prepare row =
      { row
      , check: find (\c -> not (c.holds row.new)) checks
      , keys: uniques <#> \u -> { name: u.name, same: u.same row.new, conflict: any (\other -> other.nth /= row.nth && u.same row.new other.old) all' }
      }
    conflictAfter prior item = case item.check of
      Just { name } -> Just (Check name)
      Nothing -> Unique <<< _.name <$> find (\u -> u.conflict || maybe false u.same prior) item.keys
    violations | null uniques = if null checks then [] else nub (mapMaybe (broken t [] <<< _.new) changing)
    violations | otherwise = nub do
      let prepared = map prepare changing
      let possibleFirst = filter (isNothing <<< conflictAfter Nothing) prepared
      item <- prepared
      let earlier = filter (\done -> done.row.nth /= item.row.nth) possibleFirst
      nub (mapMaybe (\prior -> conflictAfter prior item) ([ Nothing ] <> map (Just <<< _.row.new) earlier))
  in
    if (not (null uniques) && any takesPlace changing) || length violations > 1 then Left "it depends on which row this update changes first, and SQLite doesn't promise an order"
    else Right case head violations of
      Just violation -> Left violation
      Nothing -> Right { now: map _.new all', touched: not (null changing), result: map _.new changing }

-- | `DELETE ... WHERE`.
delete :: forall row. Table row -> (row -> Boolean) -> Batch Int
delete t wanted = deleteFrom (pure unit) t (const wanted)

-- | `DELETE ... WHERE ... RETURNING *`, returning the deleted rows.
deleteReturning :: forall row. Table row -> (row -> Boolean) -> Batch (Array row)
deleteReturning t wanted = deleteFromReturning (pure unit) t (const wanted)

-- | The same with subqueries, which are read before any row is gone.
deleteFrom :: forall a row. Query a -> Table row -> (a -> row -> Boolean) -> Batch Int
deleteFrom query t wanted = length <$> deleteFromReturning query t wanted

-- | `DELETE ... WHERE ... RETURNING *` with subqueries.
deleteFromReturning :: forall a row. Query a -> Table row -> (a -> row -> Boolean) -> Batch (Array row)
deleteFromReturning (Query query) (Table t) wanted = Batch \undo -> do
  a <- query
  before <- Ref.read t.rows
  let { yes: deleted, no: kept } = partition (wanted a) before
  if null deleted then pure (Right [])
  else do
    Ref.modify_ (Ref.write before t.rows *> _) undo
    Ref.write kept t.rows
    extraChecks <- Ref.new []
    handlers <- Ref.read t.onDeletes
    cascaded <- runDeleteHandlers handlers deleted undo extraChecks
    case cascaded of
      Left violation -> pure (Left violation)
      Right _ -> do
        ownRefs <- Ref.read t.references
        moreRefs <- Ref.read extraChecks
        fine <- sequence (ownRefs <> moreRefs)
        pure (if all identity fine then Right deleted else Left ForeignKey)

-- | The first thing that is wrong with a row next to these others.
broken :: forall row. Table row -> Array row -> row -> Maybe Violation
broken (Table { checks, uniques }) others row = case find (\c -> not (c.holds row)) checks of
  Just { name } -> Just (Check name)
  Nothing -> Unique <<< _.name <$> find (\u -> any (u.same row) others) uniques

-- | What a statement makes of the rows in a table, and what it gives back. On the outside is why
-- | nobody can tell, which stops the check. It looks at foreign keys once it is done with all rows.
change :: forall a b row. Query a -> Table row -> (a -> Array row -> Either String (Either Violation { now :: Array row, touched :: Boolean, result :: b })) -> Batch b
change (Query query) (Table t) f = Batch \undo -> do
  a <- query
  before <- Ref.read t.rows
  f a before # either throw case _ of
    Left violation -> pure (Left violation)
    Right { touched: false, result } -> pure (Right result)
    Right { now, result } -> do
      Ref.modify_ (Ref.write before t.rows *> _) undo
      Ref.write now t.rows
      fine <- sequence =<< Ref.read t.references
      pure (if all identity fine then Right result else Left ForeignKey)
