-- | Runs transactions in every order in a Postgres of its own.
module Test.Database.Postgres (Tables(..), endsIn, installed, withServer) where

import Prelude

import Control.Parallel (parTraverse, parTraverse_)
import Control.Promise (Promise, toAffE)
import Data.Array (all, concatMap, drop, dropWhile, filterA, fromFoldable, head, index, length, mapWithIndex, null, snoc, sort, take, zip, (..))
import Data.Either (Either(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (joinWith)
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, attempt, bracket, forkAff)
import Effect.Class (liftEffect)
import Effect.Exception (message)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Machine.Forever (at)
import Test.Database.Cases (Case, Statement(..), level, start)

foreign import data Client :: Type

-- | A folder with a socket, and what stops the server.
type Server = { folder :: String, stop :: Effect (Promise Unit) }

foreign import installed :: Effect Boolean
foreign import startServer :: Effect (Promise Server)
foreign import connect :: String -> Effect (Promise Client)
foreign import close :: Client -> Effect (Promise Unit)

-- | How many rows it was about, and what is in them. Fails with the code of the error.
foreign import queryImpl :: Client -> String -> Effect (Promise { count :: Int, rows :: Array (Array String) })

query :: Client -> String -> Aff { count :: Int, rows :: Array (Array String) }
query client text = toAffE (queryImpl client text)

withServer :: forall a. (String -> Aff a) -> Aff a
withServer use = bracket (toAffE startServer) (\{ stop } -> toAffE stop) (use <<< _.folder)

-- | A serializable transaction gets in the way of more others than it has to, as Postgres
-- | locks all of a small table when it looks for something. With an index and many rows in
-- | between, that is close to only what it looks for.
data Tables = Small | Indexed

derive instance Eq Tables

-- | How each of the cases can end, several at a time.
endsIn :: Tables -> String -> Array Case -> Aff (Array (Set String))
endsIn tables folder cases = do
  todo <- liftEffect (Ref.new (mapWithIndex Tuple cases))
  ends <- liftEffect (Ref.new Map.empty)
  0 .. 3 # parTraverse_ \nth -> bracket (parTraverse (const open) (0 .. 3)) (parTraverse_ (toAffE <<< close)) \clients -> work tables (t nth) clients todo ends
  fromFoldable <<< Map.values <$> liftEffect (Ref.read ends)
  where
  t nth = "t" <> show nth
  open = do
    client <- toAffE (connect folder)
    when (tables == Indexed) (void (query client "set enable_seqscan = off; set enable_bitmapscan = off"))
    pure client

work :: Tables -> String -> Array Client -> Ref (Array (Tuple Int Case)) -> Ref (Map Int (Set String)) -> Aff Unit
work tables t clients todo ends = do
  next <- liftEffect (Ref.modify' (\cases -> { state: drop 1 cases, value: head cases }) todo)
  case next of
    Nothing -> pure unit
    Just (Tuple nth c) -> do
      found <- everyOrder Set.empty [ [] ]
      liftEffect (Ref.modify_ (Map.insert nth found) ends)
      work tables t clients todo ends
      where
      -- Each starts with other choices.
      everyOrder found starts = case head starts of
        Nothing -> pure found
        Just given -> do
          { choices, end } <- oneOrder tables t (at clients 0) (drop 1 clients) c given
          let
            others = do
              Tuple nth' { count } <- drop (length given) (mapWithIndex Tuple choices)
              other <- drop 1 (0 .. (count - 1))
              pure (snoc (map _.taken (take nth' choices)) other)
          everyOrder (Set.insert end found) (drop 1 starts <> others)

data State = Free | Busy | Over

derive instance Eq State

data Step
  = Plain Statement
  | InSavepoint { first :: Boolean, last :: Boolean, statement :: Statement }

type Session = { client :: Client, pid :: String, todo :: Ref (Array Step), log :: Ref String, sublog :: Ref String, state :: Ref State }

compile :: Array Statement -> Array Step
compile = concatMap case _ of
  Savepoint body -> mapWithIndex (\i s -> InSavepoint { first: i == 0, last: i == length body - 1, statement: s }) body
  s -> [ Plain s ]

isSameSavepoint :: Step -> Boolean
isSameSavepoint = case _ of
  InSavepoint { first } -> not first
  _ -> false

-- | Statements go one after another, where one that has to wait lets others go first.
oneOrder :: Tables -> String -> Client -> Array Client -> Case -> Array Int -> Aff { choices :: Array { taken :: Int, count :: Int }, end :: String }
oneOrder tables t main clients c given = do
  _ <- query main $ "drop table if exists " <> t <> "; create table " <> t <> " (id " <> number <> " primary key, n " <> number <> (if c.unique then " unique" else "") <> "); insert into " <> t <> " values " <> joinWith ", " (map values start) <> others
  sessions <- for (zip clients c.programs) \(Tuple client program) -> do
    { rows } <- query client "select pg_backend_pid()"
    _ <- query client ("begin isolation level " <> level c.isolation)
    liftEffect ({ client, pid: joinWith "" (join rows), todo: _, log: _, sublog: _, state: _ } <$> Ref.new (compile program) <*> Ref.new "" <*> Ref.new "" <*> Ref.new Free)
  choices <- go sessions []
  logs <- liftEffect (traverse (Ref.read <<< _.log) sessions)
  { rows } <- query main ("select id, n from " <> t <> " where id = trunc(id)")
  pure { choices, end: joinWith " | " logs <> " => " <> shownRows rows }
  where
  number = if tables == Indexed then "numeric" else "int"
  -- What nobody looks for, so that each number has pages of its own.
  others = case tables of
    Small -> ""
    Indexed -> "; insert into " <> t <> " select k + j / 1000.0, k + j / 1000.0 from generate_series(0, 6) k, generate_series(1, 900) j; create index on " <> t <> " (n); analyze " <> t

  go :: Array Session -> Array { taken :: Int, count :: Int } -> Aff (Array { taken :: Int, count :: Int })
  go sessions choices = do
    free <- having Free sessions
    busy <- having Busy sessions
    waiting <- if null busy then pure true else allWait busy
    case length free of
      0 | null busy -> pure choices
      count | count > 0 && waiting -> do
        -- There can be fewer than the last time, when Postgres failed another one of a deadlock.
        let taken = min (fromMaybe 0 (index given (length choices))) (count - 1)
        _ <- forkAff (step (at free taken))
        go sessions (snoc choices { taken, count })
      _ -> go sessions choices

  having state = filterA \session -> liftEffect ((_ == state) <$> Ref.read session.state)

  allWait busy = do
    { rows } <- query main ("select cardinality(pg_blocking_pids(p)) > 0 from unnest(array[" <> joinWith ", " (map _.pid busy) <> "]) p")
    pure (all (_ == [ "true" ]) rows)

  step { client, todo, log, sublog, state } = do
    next <- liftEffect do
      Ref.write Busy state
      Ref.modify' (\steps -> { state: drop 1 steps, value: head steps }) todo
    case next of
      Nothing -> attempt (query client "commit") >>= case _ of
        Right _ -> liftEffect (Ref.write Over state)
        Left e -> do
          _ <- query client "rollback"
          liftEffect (Ref.write ("failed: " <> meaning (message e)) log *> Ref.write Over state)
      Just (Plain statement) -> attempt (query client (sql t statement)) >>= case _ of
        Right { count, rows } -> liftEffect do
          Ref.modify_ (_ <> (if reads statement then shownRows rows else show count) <> ";") log
          Ref.write Free state
        Left e -> do
          _ <- query client "rollback"
          liftEffect (Ref.write ("failed: " <> meaning (message e)) log *> Ref.write Over state)
      Just (InSavepoint { first, last, statement }) -> do
        when first do
          _ <- query client "savepoint sp"
          liftEffect (Ref.write "" sublog)
        attempt (query client (sql t statement)) >>= case _ of
          Right { count, rows } -> do
            let out = (if reads statement then shownRows rows else show count) <> ";"
            liftEffect (Ref.modify_ (_ <> out) sublog)
            when last do
              _ <- query client "release savepoint sp"
              sub <- liftEffect (Ref.read sublog)
              liftEffect (Ref.modify_ (_ <> "sp(" <> sub <> ");") log)
            liftEffect (Ref.write Free state)
          Left e -> do
            _ <- query client "rollback to savepoint sp; release savepoint sp"
            liftEffect do
              Ref.modify_ (dropWhile isSameSavepoint) todo
              Ref.modify_ (_ <> "sp-failed(" <> meaning (message e) <> ");") log
              Ref.write Free state

  meaning = case _ of
    "40001" -> "could not serialize access"
    "40P01" -> "deadlock detected"
    "23505" -> "duplicate key in t"
    "55P03" -> "could not obtain lock on row in relation \"t\""
    other -> other

  shownRows = joinWith "," <<< sort <<< map (joinWith ":")

values :: { id :: Int, n :: Int } -> String
values { id, n } = "(" <> show id <> ", " <> show n <> ")"

reads :: Statement -> Boolean
reads = case _ of
  Select _ -> true
  SelectForUpdate _ -> true
  SelectForUpdateSkipLocked _ -> true
  SelectForUpdateNoWait _ -> true
  Upsert _ _ -> true
  UpsertOnN _ _ -> true
  _ -> false

sql :: String -> Statement -> String
sql t = case _ of
  Select n -> "select id, n from " <> t <> has n
  SelectForUpdate n -> "select id, n from " <> t <> has n <> " for update"
  SelectForUpdateSkipLocked n -> "select id, n from " <> t <> has n <> " for update skip locked"
  SelectForUpdateNoWait n -> "select id, n from " <> t <> has n <> " for update nowait"
  Update n new -> "update " <> t <> " set n = " <> show new.n <> has n
  UpdateById id new -> "update " <> t <> " set n = " <> show new.n <> " where id = " <> show id
  Delete n -> "delete from " <> t <> has n
  Insert row -> "insert into " <> t <> " values " <> values row
  InsertIfNew row -> "insert into " <> t <> " values " <> values row <> " on conflict do nothing"
  Upsert row delta -> "insert into " <> t <> " values " <> values row <> " on conflict (id) do update set n = ((" <> t <> ".n + " <> show delta <> ") % 4) + 1 returning id, n"
  UpsertOnN row delta -> "insert into " <> t <> " values " <> values row <> " on conflict (n) do update set n = ((" <> t <> ".n + " <> show delta <> ") % 4) + 1 returning id, n"
  Savepoint _ -> ""
  where
  has n = " where n = " <> show n
