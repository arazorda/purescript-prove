-- | Random batches that run at the same time.
module Test.Turso.Cases (Batch, Case, Item, Line, Note, Statement(..), Tag, cases, end, items, lines, notes, reads, startItems, startLines, startNotes, startTags, tags) where

import Prelude

import Data.Array (replicate, sort)
import Data.Generic.Rep (class Generic)
import Data.Maybe (Maybe(..), maybe)
import Data.Show.Generic (genericShow)
import Data.String (joinWith)
import Data.Traversable (sequence)
import Effect (Effect)
import Test.Random (below, chance, newRandom, oneOf)
import Test.Report (setting)

type Item = { id :: Int, u :: Maybe Int, v :: Maybe Int, n :: Int }
type Line = { id :: Int, item :: Maybe Int, n :: Int }
type Tag = { id :: Int, item :: Int, label :: Int }
type Note = { id :: Int, item :: Maybe Int, n :: Int }

data Statement
  = Items
  | Lines
  | Tags
  | Notes
  | InsertItem Item
  | InsertItemReturning Item
  | InsertItemIfNew Item
  | InsertItemIfNewReturning Item
  | UpsertItem Item Int
  | UpsertItemReturning Item Int
  | UpsertItemByU Item
  | InsertLine Line
  | InsertLineIfNew Line
  | InsertTag Tag
  | InsertNote Note
  -- One line for each item with this `n`.
  | InsertLines Int
  | InsertLinesReturning Int
  | InsertLinesIfNew Int
  | InsertLinesIfNewReturning Int
  | UpsertLines Int
  | UpsertLinesReturning Int
  -- To the items with at least this `n`.
  | Add { from :: Int, more :: Int }
  -- The rest is about one item or line.
  | SetU Int (Maybe Int)
  | SetBoth Int Int
  | SetItem Int (Maybe Int)
  | BumpItemReturning Int Int
  -- To each item how many lines it has.
  | AddLines
  | AddLinesReturning
  | DeleteItem Int
  | DeleteItemReturning Int
  | DeleteLines Int
  -- Of the items with this `n`.
  | DeleteLinesOf Int
  | DeleteLinesOfReturning Int

derive instance Generic Statement _

instance Show Statement where
  show = genericShow

type Batch = Array Statement

-- | Each of the programs has batches that go one after another.
type Case = Array (Array Batch)

startItems :: Array Item
startItems = [ { id: 1, u: Just 1, v: Just 1, n: 1 }, { id: 2, u: Just 2, v: Nothing, n: 2 }, { id: 3, u: Nothing, v: Nothing, n: 3 } ]

startLines :: Array Line
startLines = [ { id: 1, item: Just 1, n: 1 }, { id: 2, item: Nothing, n: 2 } ]

startTags :: Array Tag
startTags = [ { id: 1, item: 1, label: 10 }, { id: 2, item: 2, label: 20 } ]

startNotes :: Array Note
startNotes = [ { id: 1, item: Just 2, n: 1 }, { id: 2, item: Just 3, n: 2 } ]

-- | The same ones each time, unless RUNS or SEED say something else.
cases :: Effect (Array Case)
cases = do
  random <- newRandom =<< setting "SEED" 1
  runs <- setting "RUNS" 400
  let
    from1 n = (1 + _) <$> below random n
    maybe' n = chance random 25 >>= if _ then pure Nothing else Just <$> from1 n
    item = { id: _, u: _, v: _, n: _ } <$> from1 5 <*> maybe' 4 <*> maybe' 4 <*> below random 6
    line = { id: _, item: _, n: _ } <$> from1 4 <*> maybe' 4 <*> from1 3
    tag = { id: _, item: _, label: _ } <$> from1 4 <*> from1 4 <*> from1 3
    note = { id: _, item: _, n: _ } <$> from1 4 <*> maybe' 4 <*> from1 3
    statement = join $ oneOf random
      [ pure Items
      , pure Lines
      , pure Tags
      , pure Notes
      , InsertItem <$> item
      , InsertItemReturning <$> item
      , InsertItemIfNew <$> item
      , InsertItemIfNewReturning <$> item
      , UpsertItem <$> item <*> oneOf random [ 1, -1, 2 ]
      , UpsertItemReturning <$> item <*> oneOf random [ 1, -1, 2 ]
      , UpsertItemByU <$> item
      , InsertLine <$> line
      , InsertLineIfNew <$> line
      , InsertTag <$> tag
      , InsertNote <$> note
      , InsertLines <$> from1 4
      , InsertLinesReturning <$> from1 4
      , InsertLinesIfNew <$> from1 4
      , InsertLinesIfNewReturning <$> from1 4
      , UpsertLines <$> from1 4
      , UpsertLinesReturning <$> from1 4
      , (\from more -> Add { from, more }) <$> from1 3 <*> oneOf random [ 1, 2, -1, -2 ]
      , SetU <$> from1 4 <*> maybe' 4
      , SetBoth <$> from1 4 <*> from1 4
      , SetItem <$> from1 3 <*> maybe' 5
      , BumpItemReturning <$> from1 4 <*> oneOf random [ 1, -1 ]
      , pure AddLines
      , pure AddLinesReturning
      , DeleteItem <$> from1 4
      , DeleteItemReturning <$> from1 4
      , DeleteLines <$> from1 3
      , DeleteLinesOf <$> from1 4
      , DeleteLinesOfReturning <$> from1 4
      ]

    some :: forall a. Int -> Effect a -> Effect (Array a)
    some n one = from1 n >>= \size -> sequence (replicate size one)
  sequence $ replicate runs do
    three <- chance random 25
    sequence (replicate (if three then 3 else 2) (some (if three then 1 else 2) (some 3 statement)))

reads :: Statement -> Boolean
reads = case _ of
  Items -> true
  Lines -> true
  Tags -> true
  Notes -> true
  InsertItemReturning _ -> true
  InsertItemIfNewReturning _ -> true
  UpsertItemReturning _ _ -> true
  InsertLinesReturning _ -> true
  InsertLinesIfNewReturning _ -> true
  UpsertLinesReturning _ -> true
  BumpItemReturning _ _ -> true
  AddLinesReturning -> true
  DeleteItemReturning _ -> true
  DeleteLinesOfReturning _ -> true
  _ -> false

items :: Array Item -> String
items = shown <<< map \{ id, u, v, n } -> [ Just id, u, v, Just n ]

lines :: Array Line -> String
lines = shown <<< map \{ id, item, n } -> [ Just id, item, Just n ]

tags :: Array Tag -> String
tags = shown <<< map \{ id, item, label } -> [ Just id, Just item, Just label ]

notes :: Array Note -> String
notes = shown <<< map \{ id, item, n } -> [ Just id, item, Just n ]

shown :: Array (Array (Maybe Int)) -> String
shown = joinWith "," <<< sort <<< map (joinWith ":" <<< map (maybe "-" show))

-- | From what each program got to see, and what is there in the end.
end :: Array (Array String) -> Array String -> String
end logs left = joinWith " | " (map (joinWith "; ") logs) <> " => " <> joinWith " & " left
