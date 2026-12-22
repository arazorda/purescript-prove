-- | Looks for runs that go on without what should happen eventually. As there are finitely
-- | many states, such a run ends in a state where it stops, or goes round forever.
module Proof.Machine.Forever (Graph, Group, Lasso, Step, at, lasso) where

import Prelude

import Control.Alternative (guard)
import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Data.Array (all, any, catMaybes, filter, find, findMap, last, length, mapWithIndex, null, replicate, reverse, snoc, unsafeIndex)
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Foldable (fold, foldl, for_, traverse_)
import Data.List (List(..), toUnfoldable, (:))
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Partial.Unsafe (unsafePartial)

-- | States and actions are numbers here.
type Step = { from :: Int, action :: Int, to :: Int }

-- | The steps out of each state, for those that it has gone on from.
type Graph = Array (Maybe (Array Step))

-- | Actions of which one has to happen at some point.
type Group = { strong :: Boolean, has :: Int -> Boolean }

-- | How to get to a state, and how to go round from there, unless it stops there.
type Lasso = { state :: Int, way :: Array Step, round :: Maybe (Array Step) }

at :: forall a. Array a -> Int -> a
at xs i = unsafePartial (unsafeIndex xs i)

-- | A run that stays inside some states forever, such that every group gets its turn, and what
-- | is `needed` comes up again and again.
lasso :: Graph -> Array Group -> { from :: Array Int, inside :: Int -> Boolean, needed :: Int -> Boolean } -> Maybe Lasso
lasso graph groups { from, inside, needed } = case find stops reached.states of
  Just state -> Just { state, way: reached.way state, round: Nothing }
  Nothing -> do
    part <- fairPart reached.states
    state <- find part.has reached.states
    pure { state, way: reached.way state, round: Just (round part state) }
  where
  size = length graph
  steps = fold <<< at graph
  reached = spread size (filter (inside <<< _.to) <<< steps) (filter inside from)
  possible state group = any (group.has <<< _.action) (steps state)
  stops state = needed state && not (any (possible state) groups)

  -- States in which it can go round forever, and be fair. Where the actions of a strong group
  -- never happen, it has to stay away from the states where they are possible.
  fairPart states = case find (\part -> length part.rest == length part.states) parts of
    Just part -> Just { states: part.states, has: \state -> partOf state == In part.nth, next }
    Nothing | null parts -> Nothing
    Nothing -> fairPart (parts >>= _.rest)
    where
    { found, partOf } = components size steps states
    next state = filter (\s -> partOf s.to == partOf state) (steps state)
    parts = catMaybes $ found # mapWithIndex \nth part -> do
      guard (any (not <<< null <<< next) part && any needed part)
      let starved = filter (\g -> not (any (any (g.has <<< _.action) <<< next) part)) groups
      guard (not (any (\g -> not g.strong && all (_ `possible` g) part) starved))
      pure { nth, states: part, rest: filter (\state -> not (any (\g -> g.strong && possible state g) starved)) part }

  round part start = if end there == start then there else there <> nearest (\s -> s.to == start) (end there)
    where
    there = foldl (\sofar wanted -> if any wanted sofar then sofar else sofar <> nearest wanted (end sofar)) [] demands
    end = maybe start _.to <<< last
    demands = snoc
      (filter (\g -> not g.strong || any (_ `possible` g) part.states) groups <#> \g s -> g.has s.action || not g.strong && not (possible s.to g))
      (needed <<< _.to)
    nearest wanted state =
      let
        around = spread size part.next [ state ]
      in
        fromMaybe [] (around.states # findMap \s -> snoc (around.way s) <$> find wanted (part.next s))

data Back = New | Start | After Step

-- | All that these lead to, breadth first, with a shortest way to each.
spread :: Int -> (Int -> Array Step) -> Array Int -> { states :: Array Int, way :: Int -> Array Step }
spread size next from = { states: seen.states, way: toUnfoldable <<< go Nil }
  where
  go after state = case at seen.backs state of
    After step -> go (step : after) step.from
    _ -> after
  seen = ST.run do
    backs <- STArray.unsafeThaw (replicate size New)
    queue <- STArray.new
    let
      visit how state = do
        back <- STArray.peek state backs
        case back of
          Just New -> do
            _ <- STArray.poke state how backs
            void (STArray.push state queue)
          _ -> pure unit
    ST.foreach from (visit Start)
    through queue \state -> ST.foreach (next state) \step -> visit (After step) step.to
    { states: _, backs: _ } <$> STArray.unsafeFreeze queue <*> STArray.unsafeFreeze backs

-- | For each of them, and those that this adds.
through :: forall r a. STArray r a -> (a -> ST r Unit) -> ST r Unit
through xs f = do
  nth <- STRef.new 0
  ST.while ((<) <$> STRef.read nth <*> STArray.length xs) do
    i <- STRef.read nth
    _ <- STRef.write (i + 1) nth
    x <- STArray.peek i xs
    traverse_ f x

data Visit = Enter Int | Leave Int

-- | The number of the component that a state is in.
data Part = Outside | Unseen | Seen | In Int

derive instance Eq Part

-- | Strongly connected components of some of the states, by Kosaraju's algorithm.
components :: Int -> (Int -> Array Step) -> Array Int -> { found :: Array (Array Int), partOf :: Int -> Part }
components size steps states = ST.run do
  parts <- STArray.unsafeThaw (replicate size Outside)
  before <- STArray.unsafeThaw (replicate size Nil)
  ST.foreach states \state -> void (STArray.poke state Unseen parts)
  done <- STArray.new
  ST.foreach states \root -> do
    stack <- STArray.unsafeThaw [ Enter root ]
    ST.while (notEq 0 <$> STArray.length stack) do
      next <- STArray.pop stack
      case next of
        Just (Enter state) -> whenIs Unseen parts state do
          _ <- STArray.poke state Seen parts
          _ <- STArray.push (Leave state) stack
          ST.foreach (steps state) \{ to } -> do
            part <- STArray.peek to parts
            case part of
              Just Outside -> pure unit
              _ -> do
                _ <- STArray.modify to (state : _) before
                void (STArray.push (Enter to) stack)
        Just (Leave state) -> void (STArray.push state done)
        Nothing -> pure unit
  found <- STArray.new
  order <- STArray.unsafeFreeze done
  ST.foreach (reverse order) \root -> whenIs Seen parts root do
    nth <- STArray.length found
    part <- STArray.unsafeThaw [ root ]
    _ <- STArray.poke root (In nth) parts
    through part \state -> do
      sources <- STArray.peek state before
      for_ (fold sources) \source -> whenIs Seen parts source do
        _ <- STArray.poke source (In nth) parts
        void (STArray.push source part)
    states' <- STArray.unsafeFreeze part
    void (STArray.push states' found)
  { found: _, partOf: _ } <$> STArray.unsafeFreeze found <*> (at <$> STArray.unsafeFreeze parts)

whenIs :: forall r. Part -> STArray r Part -> Int -> ST r Unit -> ST r Unit
whenIs part parts state act = do
  now <- STArray.peek state parts
  case now of
    Just p | p == part -> act
    _ -> pure unit
