-- | Runs transactions in every order in a Postgres of its own.
module Test.Database.Postgres (endsIn, installed, withServer) where

import Prelude

import Control.Parallel (parTraverse, parTraverse_)
import Control.Promise (Promise, toAffE)
import Data.Array (all, drop, filterA, fromFoldable, head, index, length, mapWithIndex, null, snoc, sort, take, zip, (..))
import Data.Either (Either(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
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

-- | How each of the cases can end, several at a time.
endsIn :: String -> Array Case -> Aff (Array (Set String))
endsIn folder cases = do
  todo <- liftEffect (Ref.new (mapWithIndex Tuple cases))
  ends <- liftEffect (Ref.new Map.empty)
  0 .. 3 # parTraverse_ \nth -> bracket (parTraverse (const open) (0 .. 3)) (parTraverse_ (toAffE <<< close)) \clients -> work (t nth) clients todo ends
  fromFoldable <<< Map.values <$> liftEffect (Ref.read ends)
  where
  t nth = "t" <> show nth
  open = toAffE (connect folder)

work :: String -> Array Client -> Ref (Array (Tuple Int Case)) -> Ref (Map Int (Set String)) -> Aff Unit
work t clients todo ends = do
  next <- liftEffect (Ref.modify' (\cases -> { state: drop 1 cases, value: head cases }) todo)
  case next of
    Nothing -> pure unit
    Just (Tuple nth c) -> do
      found <- everyOrder Set.empty [ [] ]
      liftEffect (Ref.modify_ (Map.insert nth found) ends)
      work t clients todo ends
      where
      -- Each starts with other choices.
      everyOrder found starts = case head starts of
        Nothing -> pure found
        Just given -> do
          { choices, end } <- oneOrder t (at clients 0) (drop 1 clients) c given
          let
            others = do
              Tuple nth' { count } <- drop (length given) (mapWithIndex Tuple choices)
              other <- drop 1 (0 .. (count - 1))
              pure (snoc (map _.taken (take nth' choices)) other)
          everyOrder (Set.insert end found) (drop 1 starts <> others)

data State = Free | Busy | Over

derive instance Eq State

type Session = { client :: Client, pid :: String, todo :: Ref (Array Statement), log :: Ref String, state :: Ref State }

-- | Statements go one after another, where one that has to wait lets others go first.
oneOrder :: String -> Client -> Array Client -> Case -> Array Int -> Aff { choices :: Array { taken :: Int, count :: Int }, end :: String }
oneOrder t main clients c given = do
  _ <- query main $ "drop table if exists " <> t <> "; create table " <> t <> " (id int primary key, n int" <> (if c.unique then " unique" else "") <> "); insert into " <> t <> " values " <> joinWith ", " (map values start)
  sessions <- for (zip clients c.programs) \(Tuple client program) -> do
    { rows } <- query client "select pg_backend_pid()"
    _ <- query client ("begin isolation level " <> level c.isolation)
    liftEffect ({ client, pid: joinWith "" (join rows), todo: _, log: _, state: _ } <$> Ref.new program <*> Ref.new "" <*> Ref.new Free)
  choices <- go sessions []
  logs <- liftEffect (traverse (Ref.read <<< _.log) sessions)
  { rows } <- query main ("select id, n from " <> t)
  pure { choices, end: joinWith " | " logs <> " => " <> shownRows rows }
  where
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

  step { client, todo, log, state } = do
    next <- liftEffect do
      Ref.write Busy state
      Ref.modify' (\statements -> { state: drop 1 statements, value: head statements }) todo
    result <- attempt (query client (maybe "commit" (sql t) next))
    case result, next of
      Right { count, rows }, Just statement -> liftEffect do
        Ref.modify_ (_ <> (if reads statement then shownRows rows else show count) <> ";") log
        Ref.write Free state
      Right _, Nothing -> liftEffect (Ref.write Over state)
      Left e, _ -> do
        _ <- query client "rollback"
        liftEffect (Ref.write ("failed: " <> meaning (message e)) log *> Ref.write Over state)

  meaning = case _ of
    "40001" -> "could not serialize access"
    "40P01" -> "deadlock detected"
    "23505" -> "duplicate key in t"
    other -> other

  shownRows = joinWith "," <<< sort <<< map (joinWith ":")

values :: { id :: Int, n :: Int } -> String
values { id, n } = "(" <> show id <> ", " <> show n <> ")"

reads :: Statement -> Boolean
reads = case _ of
  Select _ -> true
  SelectForUpdate _ -> true
  _ -> false

sql :: String -> Statement -> String
sql t = case _ of
  Select n -> "select id, n from " <> t <> has n
  SelectForUpdate n -> "select id, n from " <> t <> has n <> " for update"
  Update n new -> "update " <> t <> " set n = " <> show new.n <> has n
  UpdateById id new -> "update " <> t <> " set n = " <> show new.n <> " where id = " <> show id
  Delete n -> "delete from " <> t <> has n
  Insert row -> "insert into " <> t <> " values " <> values row
  InsertIfNew row -> "insert into " <> t <> " values " <> values row <> " on conflict do nothing"
  where
  has n = " where n = " <> show n
