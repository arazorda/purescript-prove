-- | Runs batches in every order in a `sqld` of its own, and at the same time.
module Test.Turso.Sqld (allAtOnce, endsIn, installed, withServer) where

import Prelude

import Control.Parallel (parTraverse)
import Control.Promise (Promise, toAffE)
import Data.Array (concat, drop, filter, length, mapWithIndex, modifyAt, null, sort, uncons, zipWith)
import Data.Foldable (all)
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String (joinWith)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..), fst, snd)
import Effect (Effect)
import Effect.Aff (Aff, bracket)
import Test.Turso.Cases (Batch, Case, Statement(..), end, reads, startItems, startLines, startNotes, startTags)

type Server = { url :: String, stop :: Effect (Promise Unit) }

-- | The error is empty if there was none.
type Result = { error :: String, results :: Array { count :: Int, rows :: Array (Array String) } }

foreign import installed :: Effect Boolean
foreign import startServer :: Effect (Promise Server)
foreign import runImpl :: String -> Array (Array String) -> Effect (Promise (Array Result))

run :: String -> Array (Array String) -> Aff (Array Result)
run url batches = toAffE (runImpl url batches)

withServer :: forall a. (String -> Aff a) -> Aff a
withServer use = bracket (toAffE startServer) (\{ stop } -> toAffE stop) \{ url } -> do
  _ <- run url
    [ [ "create table items (id integer primary key, u int unique, v int unique, n int not null constraint low check (n >= 1) constraint nonzero check (n <> 0) constraint high check (n <= 4))"
      , "create table lines (id integer primary key, item int references items (id), n int not null)"
      , "create table tags (id integer primary key, item int not null references items (id) on delete cascade, label int not null)"
      , "create table notes (id integer primary key, item int references items (id) on delete set null, n int not null)"
      ]
    ]
  use url

reset :: Array String
reset =
  [ "delete from lines", "delete from tags", "delete from notes", "delete from items" ]
    <> map (sql <<< InsertItem) startItems
    <> map (sql <<< InsertLine) startLines
    <> map (sql <<< InsertTag) startTags
    <> map (sql <<< InsertNote) startNotes

-- | How a case ends for every order of its batches.
endsIn :: String -> Case -> Aff (Set String)
endsIn url programs = Set.fromFoldable <$> traverse one (merged (mapWithIndex (\nth batches -> map (Tuple nth) batches) programs))
  where
  one order = do
    results <- run url ([ reset ] <> map (map sql <<< snd) order <> [ left ])
    let
      logged = zipWith (\(Tuple nth batch) result -> Tuple nth (shown batch result)) order (drop 1 results)
      logs = mapWithIndex (\nth _ -> map snd (filter (\l -> fst l == nth) logged)) programs
    pure (ended logs (drop (length order + 1) results))

-- | How it ends if the programs run at the same time.
allAtOnce :: String -> Case -> Aff String
allAtOnce url programs = do
  _ <- run url [ reset ]
  logs <- programs # parTraverse \batches -> batches # traverse \batch -> joinWith "" <<< map (shown batch) <$> run url [ map sql batch ]
  ended logs <$> run url [ left ]

left :: Array String
left = map sql [ Items, Lines, Tags, Notes ]

ended :: Array (Array String) -> Array Result -> String
ended logs results = end logs (map (rows <<< _.rows) (concat (map _.results results)))

-- | All ways to do these, where each of them stays in its order.
merged :: forall a. Array (Array a) -> Array (Array a)
merged lists
  | all null lists = [ [] ]
  | otherwise = do
      Tuple nth list <- mapWithIndex Tuple lists
      case uncons list of
        Nothing -> []
        Just { head, tail } -> map ([ head ] <> _) (merged (fromMaybe lists (modifyAt nth (const tail) lists)))

shown :: Batch -> Result -> String
shown batch { error, results }
  | error /= "" = error
  | otherwise = joinWith "," (zipWith (\statement result -> if reads statement then rows result.rows else show result.count) batch results)

rows :: Array (Array String) -> String
rows = joinWith "," <<< sort <<< map (joinWith ":")

sql :: Statement -> String
sql = case _ of
  Items -> "select id, u, v, n from items"
  Lines -> "select id, item, n from lines"
  Tags -> "select id, item, label from tags"
  Notes -> "select id, item, n from notes"
  InsertItem row -> item row
  InsertItemReturning row -> item row <> " returning id, u, v, n"
  InsertItemIfNew row -> item row <> ifNew
  InsertItemIfNewReturning row -> item row <> ifNew <> " returning id, u, v, n"
  UpsertItem row delta -> item row <> " on conflict (id) do update set n = items.n + " <> show delta
  UpsertItemReturning row delta -> item row <> " on conflict (id) do update set n = items.n + " <> show delta <> " returning id, u, v, n"
  UpsertItemByU row -> item row <> " on conflict (u) do update set n = excluded.n, v = excluded.v"
  InsertLine row -> line row
  InsertLineIfNew row -> line row <> ifNew
  InsertTag row -> tag row
  InsertNote row -> note row
  InsertLines n -> linesFor n
  InsertLinesReturning n -> linesFor n <> " returning id, item, n"
  InsertLinesIfNew n -> linesFor n <> ifNew
  InsertLinesIfNewReturning n -> linesFor n <> ifNew <> " returning id, item, n"
  UpsertLines n -> linesFor n <> " on conflict (id) do update set item = excluded.item, n = lines.n + excluded.n"
  UpsertLinesReturning n -> linesFor n <> " on conflict (id) do update set item = excluded.item, n = lines.n + excluded.n returning id, item, n"
  Add { from, more } -> "update items set n = n + " <> show more <> " where n >= " <> show from
  SetU id u -> "update items set u = " <> nullable u <> " where id = " <> show id
  SetBoth id new -> "update items set u = " <> show new <> ", v = " <> show new <> " where id = " <> show id
  SetItem id to -> "update lines set item = " <> nullable to <> " where id = " <> show id
  BumpItemReturning id more -> "update items set n = n + " <> show more <> " where id = " <> show id <> " returning id, u, v, n"
  AddLines -> "update items set n = n + (select count(*) from lines where item = items.id) where id in (select item from lines)"
  AddLinesReturning -> "update items set n = n + (select count(*) from lines where item = items.id) where id in (select item from lines) returning id, u, v, n"
  DeleteItem id -> "delete from items where id = " <> show id
  DeleteItemReturning id -> "delete from items where id = " <> show id <> " returning id, u, v, n"
  DeleteLines n -> "delete from lines where n = " <> show n
  DeleteLinesOf n -> "delete from lines where item in (select id from items where n = " <> show n <> ")"
  DeleteLinesOfReturning n -> "delete from lines where item in (select id from items where n = " <> show n <> ") returning id, item, n"
  where
  ifNew = " on conflict do nothing"
  nullable = maybe "null" show
  item { id, u, v, n } = "insert into items values (" <> joinWith ", " [ show id, nullable u, nullable v, show n ] <> ")"
  line { id, item: of', n } = "insert into lines values (" <> joinWith ", " [ show id, nullable of', show n ] <> ")"
  tag { id, item: of', label } = "insert into tags values (" <> joinWith ", " [ show id, show of', show label ] <> ")"
  note { id, item: of', n } = "insert into notes values (" <> joinWith ", " [ show id, nullable of', show n ] <> ")"
  linesFor n = "insert into lines select id, id, n from items where n = " <> show n <> " order by id"
