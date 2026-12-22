-- | A database for an `EveryOrder`. Its transactions see each other, wait for each other
-- | and fail as those of Postgres do. The tests compare the two.
module Proof.Database
  ( Database
  , Isolation(..)
  , Table
  , Transaction
  , Unique
  , delete
  , insert
  , insertIfNew
  , newDatabase
  , newDatabaseWith
  , rows
  , savepoint
  , select
  , selectForUpdate
  , selectForUpdateNoWait
  , selectForUpdateSkipLocked
  , table
  , transaction
  , unique
  , update
  , upsert
  , upsertOn
  ) where

import Prelude

import Control.Alt ((<|>))
import Data.Array (drop, elem, filter, find, fromFoldable, last, length, mapMaybe, nub, null, snoc, sortWith, take, uncons, (:))
import Data.Either (Either(..))
import Data.Foldable (any, for_, or, sequence_)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, maybe)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, attempt, effectCanceler, generalBracket, makeAff, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (Error, error)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime, choose)
import Proof.Network (onCrash, resumeHere)

data Isolation = ReadCommitted | RepeatableRead | Serializable

derive instance Eq Isolation

type Pool =
  { limit :: Int
  , active :: Ref Int
  , waiters :: Ref (Array { id :: Int, go :: Effect Unit })
  }

-- | Transactions have a number, and so does each commit, counting up.
newtype Database = Database
  { ids :: Ref Int
  , commits :: Ref Int
  , tables :: Ref (Array Changes)
  , waiting :: Ref (Array Waiting)
  -- The serializable transactions that didn't fail: the last commit they see, and their own.
  , serial :: Ref (Map Int { sees :: Int, commit :: Maybe Int })
  , pool :: Maybe Pool
  }

type Waiting = { id :: Int, on :: Int, doing :: String, go :: Either Error Unit -> Effect Unit }

newtype Victim = Victim { id :: Int, doing :: String }

instance Show Victim where
  show (Victim { doing }) = doing

-- | What the database has to do in each table, whatever is in it.
type Changes =
  { save :: Int -> Int -> Effect Boolean
  , release :: Int -> Effect Unit
  , snapshot :: Int -> Effect (Effect Unit)
  , hasWrites :: Int -> Effect Boolean
  , conflicts :: Effect (Array { reader :: Int, writer :: Int, scan :: Boolean, exact :: Boolean })
  }

newtype Table key row = Table
  { name :: String
  , key :: row -> key
  -- The key and what else has to be unique, in the order they are looked at.
  , uniques :: Array { nth :: Int, same :: row -> row -> Boolean }
  , versions :: Ref (Array { commit :: Int, rows :: Map key row })
  -- When each row was last written or deleted, and inserted.
  , written :: Ref (Map key { last :: Int, new :: Int })
  -- As long as a new row waits, it is only known to those of the uniques that it has passed.
  , held :: Ref (Map key { by :: Int, change :: Change row, passed :: Int })
  -- For serializable transactions. A `scan` reads what the transaction sees, and Postgres may
  -- take it for more rows. The others are about the row that a transaction writes.
  , reads :: Ref (Array { by :: Int, scan :: Boolean, wanted :: row -> Boolean })
  , writes :: Ref (Array { by :: Int, row :: row })
  }

data Change row = Locked | Insert row | Update row | Removed

data LockMode = LockWait | LockSkipLocked | LockNoWait

newtype Transaction = Transaction
  { db :: Database
  , id :: Int
  , isolation :: Isolation
  -- The last commit that it sees.
  , sees :: Ref (Maybe Int)
  , doing :: Ref String
  , failed :: Ref Boolean
  , savepoints :: Ref Int
  }

newtype Unique row = Unique (row -> row -> Boolean)

-- | No two rows may have the same of this.
unique :: forall row a. Eq a => (row -> a) -> Unique row
unique f = Unique \a b -> f a == f b

newDatabase :: Aff Database
newDatabase = makeDatabase Nothing

-- | A database with a connection pool limit. At most `connections` transactions may run at
-- | once; additional transactions wait until one finishes or its process crashes.
newDatabaseWith :: { connections :: Int } -> Aff Database
newDatabaseWith { connections } = do
  when (connections <= 0) (throwError (error "connection pool size must be positive"))
  pool <- liftEffect $ { limit: connections, active: _, waiters: _ } <$> Ref.new 0 <*> Ref.new []
  makeDatabase (Just pool)

makeDatabase :: Maybe Pool -> Aff Database
makeDatabase pool = liftEffect $ map Database $ { ids: _, commits: _, tables: _, waiting: _, serial: _, pool }
  <$> Ref.new 0
  <*> Ref.new 0
  <*> Ref.new []
  <*> Ref.new []
  <*> Ref.new Map.empty

-- | A table with a primary key, other things that have to be unique, and what is in it at
-- | the start.
table :: forall key row. Ord key => Database -> String -> (row -> key) -> Array (Unique row) -> Array row -> Aff (Table key row)
table (Database db) name key uniques start = liftEffect do
  let ordered = mapWithIndex (\nth (Unique same) -> { nth, same }) (unique key : uniques)
  t <- { name, key, uniques: ordered, versions: _, written: _, held: _, reads: _, writes: _ }
    <$> Ref.new [ { commit: 0, rows: Map.fromFoldable (map (\row -> Tuple (key row) row) start) } ]
    <*> Ref.new Map.empty
    <*> Ref.new Map.empty
    <*> Ref.new []
    <*> Ref.new []
  Ref.modify_ (_ `snoc` { save: save t, release: release t, snapshot: snapshot t, hasWrites: hasWrites t, conflicts: conflicts t }) db.tables
  pure (Table t)
  where
  hasWrites t id = any (\w -> w.by == id) <$> Ref.read t.writes
  save t id n = do
    changes <- Map.filter changed <<< Map.filter (\h -> h.by == id) <$> Ref.read t.held
    unless (Map.isEmpty changes) do
      now <- at t n
      Ref.modify_ (_ `snoc` { commit: n, rows: Map.union (Map.mapMaybe (contents <<< _.change) changes) (Map.difference now changes) }) t.versions
      written <- Ref.read t.written
      let
        stamp k = case _ of
          { change: Insert _ } -> { last: n, new: n }
          _ -> { last: n, new: maybe 0 _.new (Map.lookup k written) }
      Ref.write (Map.union (mapWithIndex stamp changes) written) t.written
    pure (not (Map.isEmpty changes))
  release t id = do
    held <- Ref.read t.held
    when (any (\h -> h.by == id) held) (Ref.write (Map.filter (\h -> h.by /= id) held) t.held)
  snapshot t id = do
    saved <- Map.filter (\h -> h.by == id) <$> Ref.read t.held
    pure do
      current <- Ref.read t.held
      Ref.write (Map.union saved (Map.filter (\h -> h.by /= id) current)) t.held
  conflicts t = do
    reads <- Ref.read t.reads
    writes <- Ref.read t.writes
    pure do
      read <- reads
      write <- filter (\w -> w.by /= read.by && (read.scan || read.wanted w.row)) writes
      pure { reader: read.by, writer: write.by, scan: read.scan, exact: read.wanted write.row }

changed :: forall row r. { change :: Change row | r } -> Boolean
changed { change } = case change of
  Locked -> false
  _ -> true

contents :: forall row. Change row -> Maybe row
contents = case _ of
  Insert row -> Just row
  Update row -> Just row
  _ -> Nothing

-- | What is committed.
rows :: forall key row. Table key row -> Effect (Array row)
rows (Table t) = maybe [] (fromFoldable <<< _.rows) <<< last <$> Ref.read t.versions

at :: forall key row r. { versions :: Ref (Array { commit :: Int, rows :: Map key row }) | r } -> Int -> Effect (Map key row)
at t n = maybe Map.empty _.rows <<< last <<< filter (\v -> v.commit <= n) <$> Ref.read t.versions

-- | Commits if this ends well, and undoes everything if it fails. As in Postgres, once a
-- | statement fails, all others in the transaction do. If you catch that and go on to the
-- | end, nothing is saved, and nothing says so.
transaction :: forall a. Database -> Isolation -> (Transaction -> Aff a) -> Aff a
transaction db@(Database d) isolation body = case d.pool of
  Nothing -> runWith (pure unit)
  Just pool -> do
    anyTime "acquire connection"
    release <- acquireSlot d.ids pool
    generalBracket (pure release) { killed: const liftEffect, failed: const liftEffect, completed: const liftEffect } runWith
  where
  runWith release = generalBracket (liftEffect (begin release)) { killed: const over, failed: const over, completed: const over } \{ tx } ->
    body tx <* commit tx
  begin release = do
    tx <- map Transaction $ { db, id: _, isolation, sees: _, doing: _, failed: _, savepoints: _ }
      <$> Ref.modify (_ + 1) d.ids
      <*> Ref.new Nothing
      <*> Ref.new ""
      <*> Ref.new false
      <*> Ref.new 0
    forget <- onCrash (end tx *> release)
    pure { tx, forget }
  over { tx, forget } = liftEffect (forget *> end tx)

acquireSlot :: Ref Int -> Pool -> Aff (Effect Unit)
acquireSlot ids pool = makeAff \done -> do
  active <- Ref.read pool.active
  if active < pool.limit then do
    Ref.write (active + 1) pool.active
    release <- makeRelease pool
    done (Right release)
    pure mempty
  else do
    waiterId <- Ref.modify (_ + 1) ids
    resume <- resumeHere
    let remove = Ref.modify_ (filter (\w -> w.id /= waiterId)) pool.waiters
    forget <- onCrash remove
    let
      go = do
        forget
        release <- makeRelease pool
        resume (done (Right release))
    Ref.modify_ (_ `snoc` { id: waiterId, go }) pool.waiters
    pure (effectCanceler (forget *> remove))

makeRelease :: Pool -> Effect (Effect Unit)
makeRelease pool = do
  released <- Ref.new false
  pure do
    already <- Ref.read released
    unless already do
      Ref.write true released
      waiters <- Ref.read pool.waiters
      case uncons waiters of
        Just { head, tail } -> do
          Ref.write tail pool.waiters
          head.go
        Nothing ->
          Ref.modify_ (_ - 1) pool.active

commit :: Transaction -> Aff Unit
commit tx@(Transaction { db: Database db, id, failed }) = do
  anyTime "commit"
  undone <- liftEffect (Ref.read failed)
  unless undone do
    whenM (refused tx) (throwError notSerializable)
    liftEffect do
      n <- (_ + 1) <$> Ref.read db.commits
      tables <- Ref.read db.tables
      changes <- traverse (\t -> t.save id n) tables
      wroteAny <- traverse (\t -> t.hasWrites id) tables
      let advanced = or changes || or wroteAny
      when advanced (Ref.write n db.commits)
      Ref.modify_ (Map.update (Just <<< _ { commit = Just (if advanced then n else n - 1) }) id) db.serial

-- | Gives back its locks, and lets those go on that wait for them. What wasn't committed is
-- | gone.
end :: Transaction -> Effect Unit
end (Transaction { db: Database db, id }) = do
  Ref.read db.tables >>= \tables -> for_ tables \t -> t.release id
  serial <- Ref.read db.serial
  when (maybe false (\s -> s.commit == Nothing) (Map.lookup id serial)) (Ref.write (Map.delete id serial) db.serial)
  waiting <- Ref.read db.waiting
  let done w = w.on == id || w.id == id
  when (any done waiting) do
    Ref.write (filter (not done) waiting) db.waiting
    for_ (filter (\w -> w.on == id) waiting) \w -> w.go (Right unit)

-- | Wakes transactions waiting on this one, e.g. after rolling back to a savepoint.
wakeWaiters :: Transaction -> Effect Unit
wakeWaiters (Transaction { db: Database db, id }) = do
  waiting <- Ref.read db.waiting
  let forMe w = w.on == id
  when (any forMe waiting) do
    Ref.write (filter (not forMe) waiting) db.waiting
    for_ (filter forMe waiting) \w -> w.go (Right unit)

-- | Runs statements under a Postgres savepoint. If they fail, rolls back only the changes
-- | and locks made inside the savepoint, leaving the outer transaction usable.
savepoint :: forall a. Transaction -> Aff a -> Aff (Either Error a)
savepoint tx@(Transaction { db: Database db, id, failed, savepoints }) body = do
  whenM (liftEffect (Ref.read failed)) (throwError (error "the transaction has failed already"))
  generalBracket (liftEffect acquire) { killed: const abort, failed: const leave, completed: const leave } \restore ->
    attempt body >>= case _ of
      Left e -> do
        liftEffect (restore *> wakeWaiters tx *> Ref.write false failed)
        pure (Left e)
      Right a -> do
        broken <- liftEffect (Ref.read failed)
        if broken then do
          depth <- liftEffect (Ref.read savepoints)
          when (depth == 1) (liftEffect (end tx))
          throwError (error "the transaction has failed already")
        else pure (Right a)
  where
  acquire = do
    tables <- Ref.read db.tables
    let count = length tables
    restores <- traverse (\t -> t.snapshot id) tables
    Ref.modify_ (_ + 1) savepoints
    pure do
      sequence_ restores
      current <- Ref.read db.tables
      for_ (drop count current) \t -> t.release id
  leave _ = liftEffect (Ref.modify_ (_ - 1) savepoints)
  abort restore = liftEffect (restore *> wakeWaiters tx *> Ref.write false failed *> Ref.modify_ (_ - 1) savepoints)

-- | Some order one after another has to explain what all of them saw. Postgres makes sure of
-- | that by failing some, and not only those that have to: if one of them missed what another
-- | changed, and somebody missed what that one changed, it may fail.
refused :: Transaction -> Aff Boolean
refused (Transaction { db: Database db, id }) = do
  serial <- liftEffect (Ref.read db.serial)
  conflicts <- liftEffect (join <$> (traverse _.conflicts =<< Ref.read db.tables))
  let
    known = conflicts # mapMaybe \{ reader, writer, scan, exact } -> do
      r <- Map.lookup reader serial
      w <- Map.lookup writer serial
      let
        unseen = scan && not (w.commit `isBefore` Just r.sees)
        later = not scan && not (w.commit `isBefore` r.commit)
      pure { reader, writer, exact, missed: unseen && not (r.commit `isBefore` Just w.sees), readerFirst: unseen || later }
    -- What has no commit yet comes last.
    isBefore a b = isJust a && maybe true (\n -> maybe false (_ <= n) a) b
    committed one = isJust (_.commit =<< Map.lookup one serial)
    ends one = one == id || committed one
    -- Which has to come first.
    order = filter (\c -> c.exact && ends c.reader && ends c.writer) known <#> \c ->
      if c.readerFirst then Tuple c.reader c.writer else Tuple c.writer c.reader
    after found = case filter (\one -> not (elem one found)) (order # mapMaybe \(Tuple a b) -> if elem a found then Just b else Nothing) of
      [] -> found
      more -> after (nub (found <> more))
    missed = filter _.missed known
    risky = or do
      { reader, writer: middle } <- missed
      other <- missed
      pure (other.reader == middle && committed other.writer && (middle == id || reader == id && committed middle))
  if any (\(Tuple a b) -> b == id && elem a (after [ id ])) order then pure true
  else if risky then choose "refused, because of what others changed" [ false, true ]
  else pure false

notSerializable :: Error
notSerializable = error "could not serialize access"

statement :: forall key row a. Transaction -> String -> Table key row -> (Int -> Aff a) -> Aff a
statement tx@(Transaction { db: Database db, id, isolation, sees, doing, failed, savepoints }) name (Table t) body = do
  let what = name <> " " <> t.name
  anyTime what
  whenM (liftEffect (Ref.read failed)) (throwError (error "the transaction has failed already"))
  snapshot <- liftEffect $ Ref.read sees >>= case _ of
    Just n | isolation /= ReadCommitted -> pure n
    before -> do
      n <- Ref.read db.commits
      Ref.write (Just n) sees
      when (before == Nothing && isolation == Serializable) (Ref.modify_ (Map.insert id { sees: n, commit: Nothing }) db.serial)
      pure n
  liftEffect (Ref.write what doing)
  readsBefore <- liftEffect (length <$> Ref.read t.reads)
  writesBefore <- liftEffect (length <$> Ref.read t.writes)
  depth <- liftEffect (Ref.read savepoints)
  let
    undoOwn :: forall r. Int -> Array { by :: Int | r } -> Array { by :: Int | r }
    undoOwn before arr = take before arr <> filter (\entry -> entry.by /= id) (drop before arr)
    failWith e = do
      instead <- refused tx
      liftEffect do
        Ref.write true failed
        when (depth == 0) (end tx)
      throwError (if instead then notSerializable else e)
  attempt (body snapshot) >>= case _ of
    Right a -> do
      if depth > 0 && isolation == Serializable then do
        conflict <- refused tx
        if conflict then do
          liftEffect do
            Ref.write true failed
            Ref.modify_ (undoOwn readsBefore) t.reads
            Ref.modify_ (undoOwn writesBefore) t.writes
          throwError notSerializable
        else pure a
      else pure a
    Left e -> failWith e

-- | What a transaction has put there itself, and what it sees of the others. If others have
-- | deleted a row since, and it has put another one in its place, it sees both.
visible :: forall key row. Ord key => Transaction -> Table key row -> Int -> Effect { mine :: Array row, others :: Array row }
visible (Transaction { id }) (Table t) sees = do
  mine <- Map.filter (\h -> h.by == id && changed h) <$> Ref.read t.held
  written <- Ref.read t.written
  let isOther key _ = not (Map.member key mine) || maybe false (\w -> w.last > sees) (Map.lookup key written)
  others <- Map.filterWithKey isOther <$> at t sees
  pure { mine: mapMaybe (contents <<< _.change) (fromFoldable mine), others: fromFoldable others }

reading :: forall key row. Transaction -> Table key row -> Boolean -> (row -> Boolean) -> Effect Unit
reading (Transaction { id, isolation }) (Table t) scan wanted =
  when (isolation == Serializable) (Ref.modify_ (_ `snoc` { by: id, scan, wanted }) t.reads)

-- What it changes, or tries to: the row before and after.
wrote :: forall key row. Ord key => Transaction -> Table key row -> row -> Effect Unit
wrote tx@(Transaction { db: Database db, id, isolation }) t@(Table { key, versions, writes }) row = when (isolation == Serializable) do
  before <- Map.lookup (key row) <$> (at { versions } =<< Ref.read db.commits)
  Ref.modify_ (_ <> map { by: id, row: _ } (row : fromFoldable before)) writes
  reading tx t false (\other -> key other == key row)

-- | The rows for which this is true.
select :: forall key row. Ord key => Transaction -> Table key row -> (row -> Boolean) -> Aff (Array row)
select tx t wanted = statement tx "select from" t \sees -> liftEffect do
  reading tx t true wanted
  visible tx t sees <#> \{ mine, others } -> filter wanted (mine <> others)

-- | Also locks them, so that nobody else can change or lock them until this is over.
selectForUpdate :: forall key row. Ord key => Transaction -> Table key row -> (row -> Boolean) -> Aff (Array row)
selectForUpdate tx t wanted = statement tx "select for update from" t \sees -> locked LockWait tx t sees wanted pure

-- | Like `selectForUpdate`, but skips rows currently locked by another transaction instead of
-- | waiting (`SELECT ... FOR UPDATE SKIP LOCKED`).
selectForUpdateSkipLocked :: forall key row. Ord key => Transaction -> Table key row -> (row -> Boolean) -> Aff (Array row)
selectForUpdateSkipLocked tx t wanted = statement tx "select for update skip locked from" t \sees -> locked LockSkipLocked tx t sees wanted pure

-- | Like `selectForUpdate`, but fails immediately if a wanted row is locked by another
-- | transaction (`SELECT ... FOR UPDATE NOWAIT`).
selectForUpdateNoWait :: forall key row. Ord key => Transaction -> Table key row -> (row -> Boolean) -> Aff (Array row)
selectForUpdateNoWait tx t wanted = statement tx "select for update nowait from" t \sees -> locked LockNoWait tx t sees wanted pure

-- | Changes the rows for which this is true, but not their keys, and says how many there were.
update :: forall key row. Ord key => Transaction -> Table key row -> (row -> Boolean) -> (row -> row) -> Aff Int
update tx t@(Table { key, held }) wanted change = statement tx "update" t \sees -> do
  map length $ locked LockWait tx t sees wanted \row -> do
    let new = change row
    when (key new /= key row) (throwError (error "an update can't change the key here"))
    before <- liftEffect (Map.lookup (key row) <$> Ref.read held)
    place tx t 1 new case before of
      Just { change: Insert _ } -> Insert new
      _ -> Update new

-- | Deletes the rows for which this is true, and says how many there were.
delete :: forall key row. Ord key => Transaction -> Table key row -> (row -> Boolean) -> Aff Int
delete tx t@(Table { key }) wanted = statement tx "delete from" t \sees -> do
  map length $ locked LockWait tx t sees wanted \row -> do
    liftEffect (wrote tx t row)
    hold tx t 0 (key row) Removed

-- | Fails if there is one with the same key, or the same of something else that is unique.
insert :: forall key row. Ord key => Transaction -> Table key row -> row -> Aff Unit
insert tx t row = statement tx "insert into" t \_ -> place tx t 0 row (Insert row)

-- | Does nothing if there is one already, and says whether it was new. This is
-- | `ON CONFLICT DO NOTHING`.
insertIfNew :: forall key row. Ord key => Transaction -> Table key row -> row -> Aff Boolean
insertIfNew tx t@(Table { key, uniques }) row = statement tx "insert if new into" t \sees ->
  inTheWay tx t Nothing uniques row >>= case _ of
    Just existing -> do
      -- Postgres `ON CONFLICT DO NOTHING` does not take an `SIReadLock` on a conflicting row,
      -- so it can allow write skew if another transaction later changes or deletes that row.
      -- Keeping `exact = false` (via `const false`) permits that real Postgres outcome while
      -- `scan = true` still explores serialization refusal via `missed`.
      liftEffect (reading tx t true (const false))
      unless existing.mine (unchangedSince tx t sees existing.key)
      pure false
    Nothing -> do
      liftEffect (wrote tx t row)
      true <$ hold tx t (length uniques) (key row) (Insert row)

-- | Inserts a row, or if one with the same primary key already exists, locks and updates it.
-- | This is `INSERT ... ON CONFLICT (<key>) DO UPDATE`.
upsert :: forall key row. Ord key => Transaction -> Table key row -> row -> (row -> row) -> Aff row
upsert tx t@(Table { key }) row change = upsertWith tx t (Just 0) (\a b -> key a == key b) row change

-- | Inserts a row, or if one conflicts on the given unique target, locks and updates it.
-- | This is `INSERT ... ON CONFLICT (<unique>) DO UPDATE`.
upsertOn :: forall key row. Ord key => Transaction -> Table key row -> Unique row -> row -> (row -> row) -> Aff row
upsertOn tx t (Unique same) row change = upsertWith tx t Nothing same row change

upsertWith
  :: forall key row
   . Ord key
  => Transaction
  -> Table key row
  -> Maybe Int
  -> (row -> row -> Boolean)
  -> row
  -> (row -> row)
  -> Aff row
upsertWith tx@(Transaction { db: Database db, id, isolation }) t@(Table { name, key, uniques, held, versions }) arbiterNth arbiterSame row change =
  statement tx "upsert into" t go
  where
  arbiter = { nth: fromMaybe 1 arbiterNth, same: arbiterSame }

  go sees =
    inTheWay tx t Nothing [ arbiter ] row >>= case _ of
      Just existing -> updateExisting existing
      Nothing -> case arbiterNth of
        Just 0 -> do
          place tx t 1 row (Insert row)
          pure row
        _ -> do
          prevHeld <- liftEffect (Map.lookup (key row) <$> Ref.read held)
          speculativePlace prevHeld uniques
    where
    restorePrev prevHeld = liftEffect (Ref.modify_ (maybe (Map.delete (key row)) (Map.insert (key row)) prevHeld) held)

    speculativePlace prevHeld remaining = case uncons remaining of
      Nothing -> do
        liftEffect (wrote tx t row)
        pure row
      Just { head: one, tail } -> do
        now <- liftEffect (at { versions } =<< Ref.read db.commits)
        changes <- liftEffect (Map.filter changed <$> Ref.read held)
        { mine, others } <- liftEffect (visible tx t =<< Ref.read db.commits)
        let
          clashes = maybe false (one.same row)
          except = if one.nth == 0 then Nothing else Just (key row)
          undecided (Tuple k h) = h.by /= id && (clashes (Map.lookup k now) || h.passed > one.nth && clashes (contents h.change))
          existing isMine = find (\other -> one.same row other && Just (key other) /= except) >>> map \other -> { key: key other, mine: isMine, row: other }
        case find undecided (Map.toUnfoldable changes :: Array _) of
          Just (Tuple _ h) -> do
            when (one.nth > 0) (restorePrev prevHeld)
            waitFor tx h.by
            go sees
          Nothing -> case existing true mine <|> existing false others of
            Just hit -> do
              when (one.nth > 0) (restorePrev prevHeld)
              if arbiterSame row hit.row then updateExisting hit
              else throwError (error ("duplicate key in " <> name))
            Nothing -> do
              hold tx t (one.nth + 1) (key row) (Insert row)
              speculativePlace prevHeld tail

    updateExisting existing =
      if existing.mine then do
        let new = change existing.row
        when (key new /= key existing.row) (throwError (error "an upsert can't change the key here"))
        before <- liftEffect (Map.lookup existing.key <$> Ref.read held)
        place tx t 1 new case before of
          Just { change: Insert _ } -> Insert new
          _ -> Update new
        pure new
      else lockExisting existing.key

    lockExisting k = do
      when (isolation /= ReadCommitted) (unchangedSince tx t sees k)
      liftEffect (Map.lookup k <$> Ref.read held) >>= case _ of
        Just h | h.by /= id -> waitFor tx h.by *> lockExisting k
        Just _ -> applyUpdate k false
        Nothing -> hold tx t 0 k Locked *> applyUpdate k true

    applyUpdate k lockedHere = do
      unchangedSince tx t sees k
      now <- liftEffect (at { versions } =<< Ref.read db.commits)
      case Map.lookup k now of
        Just current | arbiterSame row current -> do
          let new = change current
          when (key new /= key current) (throwError (error "an upsert can't change the key here"))
          place tx t 1 new (Update new)
          pure new
        _ -> do
          when lockedHere (liftEffect (Ref.modify_ (Map.delete k) held))
          go sees

-- Puts a row there, where it has passed so many of the uniques already.
place :: forall key row. Ord key => Transaction -> Table key row -> Int -> row -> Change row -> Aff Unit
place tx t@(Table { name, key, uniques }) passed row change = do
  liftEffect (wrote tx t row)
  when (passed > 0) (hold tx t passed (key row) change)
  for_ (drop passed uniques) \one -> do
    existing <- inTheWay tx t (if one.nth == 0 then Nothing else Just (key row)) [ one ] row
    when (isJust existing) (throwError (error ("duplicate key in " <> name)))
    hold tx t (one.nth + 1) (key row) change

-- A row that is in the way of this one, other than the one with the first key. If
-- that depends on a transaction that isn't over, it waits for it.
inTheWay :: forall key row. Ord key => Transaction -> Table key row -> Maybe key -> Array { nth :: Int, same :: row -> row -> Boolean } -> row -> Aff (Maybe { key :: key, mine :: Boolean, row :: row })
inTheWay tx@(Transaction { db: Database db, id }) t@(Table { key, held, versions }) except uniques row = go uniques
  where
  go = uncons >>> case _ of
    Nothing -> pure Nothing
    Just { head, tail } -> check head tail
  check { nth, same } tail = do
    now <- liftEffect (at { versions } =<< Ref.read db.commits)
    changes <- liftEffect (Map.filter changed <$> Ref.read held)
    { mine, others } <- liftEffect (visible tx t =<< Ref.read db.commits)
    let
      clashes = maybe false (same row)
      undecided (Tuple k h) = h.by /= id && (clashes (Map.lookup k now) || h.passed > nth && clashes (contents h.change))
      existing isMine = find (\other -> same row other && Just (key other) /= except) >>> map \other -> { key: key other, mine: isMine, row: other }
    case find undecided (Map.toUnfoldable changes :: Array _) of
      Just (Tuple _ h) -> waitFor tx h.by *> go uniques
      Nothing -> maybe (go tail) (pure <<< Just) (existing true mine <|> existing false others)

hold :: forall key row. Ord key => Transaction -> Table key row -> Int -> key -> Change row -> Aff Unit
hold (Transaction { id }) (Table { held }) passed key change = liftEffect (Ref.modify_ (Map.insert key { by: id, change, passed }) held)

-- | Transactions that go on with what they have seen first can't touch what others have
-- | changed since.
unchangedSince :: forall key row. Ord key => Transaction -> Table key row -> Int -> key -> Aff Unit
unchangedSince (Transaction { isolation }) (Table { written }) sees key = do
  row <- liftEffect (Map.lookup key <$> Ref.read written)
  when (isolation /= ReadCommitted && maybe false (\w -> w.last > sees) row) (throwError notSerializable)

-- | Locks the rows that a statement sees and wants, and does something with each that is still
-- | wanted by then, before it goes on to the next.
locked :: forall key row a. Ord key => LockMode -> Transaction -> Table key row -> Int -> (row -> Boolean) -> (row -> Aff a) -> Aff (Array a)
locked mode tx@(Transaction { db: Database db, id, isolation }) t@(Table { name, key, held, versions, written }) sees wanted use = do
  liftEffect (reading tx t true wanted)
  { mine, others } <- liftEffect (visible tx t sees)
  stamps <- liftEffect (Ref.read written)
  -- As they lie on the disk, where a row moves to the end when it changes.
  let ordered = sortWith (\row -> _.last <$> Map.lookup (key row) stamps) (filter wanted others)
  (<>) <$> (join <$> traverse one ordered) <*> traverse use (filter wanted mine)
  where
  one row = do
    when (isolation /= ReadCommitted) (unchangedSince tx t sees (key row))
    got <- lock (key row)
    if not got then pure []
    else do
      unchangedSince tx t sees (key row)
      now <- liftEffect (at { versions } =<< Ref.read db.commits)
      -- Another row with the same key isn't the one it saw.
      replaced <- liftEffect (maybe false (\w -> w.new > sees) <<< Map.lookup (key row) <$> Ref.read written)
      if replaced then pure [] else traverse use (filter wanted (fromFoldable (Map.lookup (key row) now)))
  lock k = liftEffect (Map.lookup k <$> Ref.read held) >>= case _ of
    Just h | h.by /= id -> case mode of
      LockWait -> waitFor tx h.by *> lock k
      LockSkipLocked -> pure false
      LockNoWait -> throwError (error ("could not obtain lock on row in relation \"" <> name <> "\""))
    Just _ -> pure true
    Nothing -> true <$ hold tx t 0 k Locked

-- | Until that transaction is over. If they all wait for each other, one of them has to
-- | fail, and that can be any.
waitFor :: Transaction -> Int -> Aff Unit
waitFor (Transaction { db: Database db, id, doing }) on = do
  me <- liftEffect ({ id, doing: _ } <$> Ref.read doing)
  waiting <- liftEffect (Ref.read db.waiting)
  let
    -- Those that wait for this one, if that is where it leads.
    circle one = case find (\w -> w.id == one) waiting of
      Just w | w.on == id -> [ Victim { id: w.id, doing: w.doing } ]
      Just w -> circle w.on # \more -> if null more then [] else Victim { id: w.id, doing: w.doing } : more
      Nothing -> []
  victim <- case circle on of
    [] -> pure Nothing
    others -> (\(Victim v) -> Just v.id) <$> choose "deadlock, and this fails" (Victim me : others)
  when (victim == Just id) (throwError deadlock)
  makeAff \done -> do
    resume <- resumeHere
    Ref.modify_ (_ `snoc` { id, on, doing: me.doing, go: resume <<< done }) db.waiting
    for_ (filter (\w -> victim == Just w.id) waiting) \w -> do
      Ref.modify_ (filter \other -> other.id /= w.id) db.waiting
      w.go (Left deadlock)
    pure $ effectCanceler do
      current <- Ref.read db.waiting
      when (any (\other -> other.id == id) current) (Ref.write (filter (\other -> other.id /= id) current) db.waiting)
  where
  deadlock = error "deadlock detected"
