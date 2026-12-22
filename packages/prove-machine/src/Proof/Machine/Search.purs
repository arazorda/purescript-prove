-- | Tries every action in every state a machine can reach, breadth first, so that the first
-- | broken rule it finds is also the one with the fewest steps. Rules about what happens
-- | eventually need the whole graph, so they are looked at after that.
-- |
-- | Machines with too many states are tried in part. States it hasn't gone on from are then
-- | treated as if nothing was known about them, so what it finds is still right.
module Proof.Machine.Search (Machine, Result, Rule(..), Settings, canonicalize, changes, disagreement, search) where

import Prelude

import Control.Alt ((<|>))
import Control.Monad.Rec.Class (Step(..), tailRecM)
import Control.Monad.ST.Global (Global, toEffect)
import Data.Array (all, any, catMaybes, deleteAt, drop, dropWhile, filter, find, findMap, head, index, length, mapMaybe, mapWithIndex, null, take)
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Either (Either(..))
import Data.Foldable (fold, foldl, for_)
import Data.Function (applyN)
import Data.List (List(..), reverse, toUnfoldable, (:))
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust, isNothing, maybe)
import Data.String (Pattern(..), joinWith)
import Data.String.CodeUnits as CodeUnits
import Data.Traversable (mapAccumL, traverse)
import Effect (Effect, foreachE)
import Effect.Exception (message, throw, throwException, try)
import Effect.Ref as Ref
import Proof.Machine.Forever (at, lasso)
import Proof.Machine.Forever as Forever
import Random.LCG (lcgNext, mkSeed, unSeed)
import Unsafe.Reference (unsafeRefEq)

-- | What `step` does with an action that isn't possible in a state is to return the
-- | same state. That doesn't count as a step.
-- |
-- | Everything that can happen has to be an action, also what comes from the outside,
-- | such as an answer or a timeout.
-- |
-- | If `start` is empty, zero states are reachable: universal rules hold vacuously
-- | ("checked" with "0 states") and `CanReach` rules fail.
type Machine state action =
  { start :: Array state
  , actions :: Array action
  , step :: state -> action -> state
  }

data Rule state action
  = Always String (state -> Boolean)
  -- | The first is about the states it starts in.
  | EachStep String (state -> Boolean) (state -> action -> state -> Boolean)
  | StopsOnlyWhen String (state -> Boolean)
  | CanReach String (state -> Boolean)
  | Eventually String (state -> Boolean)
  | LeadsTo String (state -> Boolean) (state -> Boolean)
  | Settles String (state -> Boolean)
  | Fair (action -> Boolean)
  | StronglyFair (action -> Boolean)
  | OnlyWhile (state -> Boolean)
  | Canonical (state -> state)

-- | How many states to try, and if there are more, how many random runs.
type Settings = { limit :: Int, samples :: Int, seed :: Int }

-- | The verdict is "checked", "sampled" or "failed".
type Result = { verdict :: String, text :: String }

-- | A state, and the step that first led to it. Those it starts in have none.
type Seen state = { state :: state, back :: Maybe Forever.Step }

data Line = Took Int | Note String

type Broken = { why :: String, lines :: Array Line }

-- | How far a random run goes.
longest :: Int
longest = 300

search :: forall state action. Ord state => Show state => Show action => Machine state action -> Array (Rule state action) -> Settings -> Effect Result
search machine rules { limit, samples, seed } = do
  -- The `CanReach` rules that haven't come up yet, in any run.
  goals <- Ref.new $ rules # mapMaybe case _ of
    CanReach name holds -> Just { name, holds }
    _ -> Nothing
  tried <- Ref.new { some: 0, all: 0 }
  broken <- early \fail -> do
    run <- newRun goals fail
    foreachE machine.start (void <<< run.begin)
    run.expandAll >>= flip Ref.write tried
    run.last
  { some, all } <- Ref.read tried
  missing <- head <$> Ref.read goals
  let amount = count some "state"
  case broken, missing of
    Just b, _ -> failed (described b)
    _, Just { name } | some == all -> failed (show name <> " is true in none of the " <> amount)
    _, _ | some == all -> pure { verdict: "checked", text: amount }
    _, _ | samples <= 0 -> failed ("not finished: nothing is wrong with the first " <> amount <> ", but there are more. Give it fewer actions, limit it with `onlyWhile`, raise `--states`, or try some of the others with `--samples`")
    _, _ -> do
      found <- sample goals
      unseen <- head <$> Ref.read goals
      let every = amount <> " and " <> count samples "random run"
      case found, unseen of
        Just b, _ -> failed (described b)
        _, Just { name } -> failed (show name <> " hasn't been true in " <> every <> ", but there are more states")
        _, _ -> pure { verdict: "sampled", text: every }
  where
  failed text = pure { verdict: "failed", text }
  actions = mapWithIndex (\nth action -> { nth, action }) machine.actions

  -- Starts with nothing seen. `fail` ends it.
  newRun goals fail = do
    known <- Ref.new Map.empty
    seen <- toEffect STArray.new :: Effect (STArray Global (Seen state))
    graph <- toEffect STArray.new
    let
      -- Goes from the start to a state, and on from there.
      broken why state more = do
        all <- toEffect (STArray.freeze seen)
        let
          path = pathTo all state
          start = maybe state _.from (head path)
        fail { why, lines: [ Note (show (at all start).state) ] <> stepsIn all path <> more all }

      -- The number of a state.
      visit back state = do
        numbers <- Ref.read known
        case Map.lookup state numbers of
          Just n -> pure n
          Nothing -> do
            let n = Map.size numbers
            Ref.write (Map.insert state n numbers) known
            void (toEffect (STArray.push { state, back: back n } seen))
            void (toEffect (STArray.push Nothing graph))
            foreachE rules case _ of
              Always name holds | not (holds state) -> broken (show name <> " doesn't hold:") n mempty
              _ -> pure unit
            Ref.modify_ (filter (\goal -> not (goal.holds state))) goals
            pure n

      begin state = do
        let canonicalState = canon state
        for_ (disagreement true rules state) \why -> fail { why, lines: [ Note (show state) ] }
        n <- visit (const Nothing) canonicalState
        foreachE rules case _ of
          EachStep name holds _ | not (holds canonicalState) -> broken (show name <> " doesn't hold at the start:") n mempty
          _ -> pure unit
        pure n

      stepsFrom n = fold <<< join <$> toEffect (STArray.peek n graph)

      -- Tries every action in a state.
      expand from = toEffect (STArray.peek from seen) >>= maybe (pure unit) \{ state } -> do
        before <- toEffect (STArray.peek from graph)
        case before of
          Just Nothing | all (goesOnFrom state) rules -> do
            steps <- toEffect STArray.new
            foreachE actions \{ nth, action } -> do
              -- It isn't called before `try` runs this.
              result <- try do
                _ <- pure unit
                pure (machine.step state action)
              case result of
                Left error -> broken ("fails with \"" <> message error <> "\":") from (const [ Took nth ])
                -- Most often it is the very same one, which is quicker to see.
                Right after | unsafeRefEq after state || after == state -> pure unit
                Right after -> do
                  for_ (disagreement false rules after) \why -> broken why from (const [ Took nth, Note (show after) ])
                  to <- visit (Just <<< { from, action: nth, to: _ }) (canon after)
                  let step = { from, action: nth, to }
                  foreachE rules case _ of
                    EachStep name _ holds | not (holds state action after) -> broken (show name <> " doesn't hold for the last step:") from (const [ Took nth, Note (changes (show state) (show after)) ])
                    _ -> pure unit
                  void (toEffect (STArray.push step steps))
            possible <- toEffect (STArray.unsafeFreeze steps)
            void (toEffect (STArray.poke from (Just possible) graph))
            when (null possible) $ foreachE rules case _ of
              StopsOnlyWhen name holds | not (holds state) -> broken ("no action is possible any more, but " <> show name <> " doesn't hold:") from mempty
              _ -> pure unit
          _ -> pure unit

      expandAll = 0 # tailRecM \n -> do
        all <- toEffect (STArray.length seen)
        if n < all && all <= limit then Loop (n + 1) <$ expand n else pure (Done { some: n, all })

      -- Goes from one state to the next, for as long as `choose` takes a step.
      walk start choose = do
        begin start >>= tailRecM \n -> do
          expand n
          maybe (Done unit) (Loop <<< _.to) <$> (choose =<< stepsFrom n)
        last

      -- The rules about what happens eventually.
      last = do
        all <- toEffect (STArray.unsafeFreeze seen)
        steps <- toEffect (STArray.unsafeFreeze graph)
        let
          every = mapWithIndex const all
          starts = filter (\n -> isNothing (at all n).back) every
          -- What happens after a state it doesn't go on from isn't known.
          goesOn n = isJust (at steps n)
          becomes name from holds = never name "become" { from, inside: \n -> goesOn n && not (at good n), needed: const true }
            where
            good = map (holds <<< _.state) all
          never name what = maybe (pure unit) (shows (show name <> " may never " <> what <> " true, because ")) <<< lasso steps groups
          shows why { state, way, round } = case round of
            Nothing -> broken (why <> "it can stop here:") start \_ -> stepsIn all way <> hint
            Just again -> broken (why <> "this can go on forever:") start \_ -> stepsIn all way <> [ Note "And then this, again and again:" ] <> stepsIn all again
            where
            start = maybe state _.from (head way)
            possible = map (\s -> show (at machine.actions s.action)) (fold (at steps state))
            hint = if null possible then [] else [ Note ("Nothing says that it goes on, with " <> joinWith " or " (take 3 possible)) ]
        foreachE rules case _ of
          Eventually name holds -> becomes name starts holds
          LeadsTo name since holds -> becomes name (filter (\n -> since (at all n).state) every) holds
          Settles name holds -> do
            let good = map (holds <<< _.state) all
            never name "stay" { from: starts, inside: goesOn, needed: not <<< at good }
          _ -> pure unit
    pure { begin, expandAll, walk, last }

  canon = canonicalize rules

  goesOnFrom state = case _ of
    OnlyWhile holds -> holds state
    _ -> true

  groups = rules # mapMaybe case _ of
    Fair has -> Just { strong: false, has: at (map has machine.actions) }
    StronglyFair has -> Just { strong: true, has: at (map has machine.actions) }
    _ -> Nothing

  stepsIn all steps = steps >>= \{ from, action, to } -> [ Took action, Note (changes (show (at all from).state) (show (at all to).state)) ]

  described { why, lines } = joinWith "\n" ([ why ] <> (mapAccumL line 1 lines).value)
  line n = case _ of
    Took action -> { accum: n + 1, value: "  " <> show n <> ". " <> show (at machine.actions action) }
    Note text -> { accum: n, value: "     " <> text }

  -- Goes on at random. Returns the first thing that is wrong, with as few steps as it can.
  sample goals = do
    -- The first ones are small if the seed is.
    state <- Ref.new (applyN lcgNext 5 (mkSeed seed))
    let
      pick :: forall a. Array a -> Effect (Maybe a)
      pick xs = index xs <<< (_ `mod` length xs) <<< unSeed <$> Ref.modify lcgNext state
      walk start choose = early \fail -> newRun goals fail >>= \run -> run.walk start choose
      randomly = pick machine.start >>= maybe (pure Nothing) \start -> do
        left <- Ref.new longest
        found <- walk start \steps -> do
          n <- Ref.modify (_ - 1) left
          if n < 0 then pure Nothing else pick steps
        traverse (shorten (again start)) found
      -- Actions that aren't possible are left out.
      again start wanted = do
        todo <- Ref.new wanted
        walk start \steps -> do
          let takes action step = step.action == action
          rest <- dropWhile (\action -> not (any (takes action) steps)) <$> Ref.read todo
          Ref.write (drop 1 rest) todo
          pure (head rest >>= \action -> find (takes action) steps)
    0 # tailRecM \n -> if n >= samples then pure (Done Nothing) else maybe (Loop (n + 1)) (Done <<< Just) <$> randomly

canonicalize :: forall state action. Array (Rule state action) -> state -> state
canonicalize rules = foldl (>>>) identity
  ( rules # mapMaybe case _ of
      Canonical f -> Just f
      _ -> Nothing
  )

-- | Why `canonical` can't be used, as far as this state tells: a rule would be about something
-- | else afterwards.
disagreement :: forall state action. Eq state => Boolean -> Array (Rule state action) -> state -> Maybe String
disagreement isStart rules state =
  if state' == state then Nothing
  else if canonicalize rules state' /= state' then Just "`canonical` changes a state again that it has changed already. All that are alike need the same one:"
  else rules # findMap case _ of
    Always name holds -> differs (show name) holds
    EachStep name holds _ | isStart -> differs (show name) holds
    StopsOnlyWhen name holds -> differs (show name) holds
    CanReach name holds -> differs (show name) holds
    Eventually name holds -> differs (show name) holds
    LeadsTo name since holds -> differs (show name) since <|> differs (show name) holds
    Settles name holds -> differs (show name) holds
    OnlyWhile holds -> differs "`onlyWhile`" holds
    _ -> Nothing
  where
  state' = canonicalize rules state
  differs name holds =
    if holds state == holds state' then Nothing
    else Just ("`canonical` takes states for the same that " <> name <> " tells apart, such as this one:")

-- | Leaves out what it can from the actions that were taken.
shorten :: (Array Int -> Effect (Maybe Broken)) -> Broken -> Effect Broken
shorten attempt = tailRecM go <<< { nth: 0, found: _ }
  where
  taken { lines } = lines # mapMaybe case _ of
    Took action -> Just action
    Note _ -> Nothing
  go { nth, found } = case deleteAt nth (taken found) of
    Nothing -> pure (Done found)
    Just fewer -> attempt fewer <#> case _ of
      Just other | other.why == found.why && length (taken other) < length (taken found) -> Loop { nth, found: other }
      _ -> Loop { nth: nth + 1, found }

-- | Runs something that can end early, with what it gives to this function.
early :: forall a. ((a -> Effect Unit) -> Effect Unit) -> Effect (Maybe a)
early body = do
  given <- Ref.new Nothing
  try (body \a -> Ref.write (Just a) given *> throw "ends early") >>= case _ of
    Right _ -> pure Nothing
    Left error -> Ref.read given >>= maybe (throwException error) (pure <<< Just)

pathTo :: forall state. Array (Seen state) -> Int -> Array Forever.Step
pathTo all = toUnfoldable <<< go Nil
  where
  go after n = case (at all n).back of
    Just step -> go (step : after) step.from
    Nothing -> after

count :: Int -> String -> String
count n what = show n <> " " <> what <> if n == 1 then "" else "s"

-- | Only what is different, for records.
changes :: String -> String -> String
changes before after = case recordFields before, recordFields after of
  Just old, Just new ->
    let
      different = catMaybes (mapWithIndex (\n field -> if index old n == Just field then Nothing else Just field) new)
    in
      if null different then after else joinWith ", " different
  _, _ -> after

-- | Splits a `Show`-formatted record string into its top-level `field: value` entries.
recordFields :: String -> Maybe (Array String)
recordFields text = do
  inner <- CodeUnits.stripPrefix (Pattern "{ ") text >>= CodeUnits.stripSuffix (Pattern " }")
  go 0 0 Nil false Nil inner
  where
  go start i stack hasColon acc s = case CodeUnits.charAt i s of
    Nothing -> case stack of
      Nil | hasColon -> Just (toUnfoldable (reverse (CodeUnits.slice start i s : acc)))
      _ -> Nothing
    Just '"' -> case skipQuoted '"' (i + 1) s of
      Just next -> go start next stack hasColon acc s
      Nothing -> Nothing
    Just '\'' | not (maybe false isIdentChar (CodeUnits.charAt (i - 1) s)) -> case skipQuoted '\'' (i + 1) s of
      Just next -> go start next stack hasColon acc s
      Nothing -> Nothing
    Just '{' -> go start (i + 1) ('}' : stack) hasColon acc s
    Just '[' -> go start (i + 1) (']' : stack) hasColon acc s
    Just '(' -> go start (i + 1) (')' : stack) hasColon acc s
    Just c | c == '}' || c == ']' || c == ')' -> case stack of
      expected : rest | expected == c -> go start (i + 1) rest hasColon acc s
      _ -> Nothing
    Just ':' | Nil <- stack, CodeUnits.charAt (i + 1) s == Just ' ' ->
      go start (i + 2) stack true acc s
    Just ',' | Nil <- stack, CodeUnits.charAt (i + 1) s == Just ' ' ->
      if hasColon then go (i + 2) (i + 2) stack false (CodeUnits.slice start i s : acc) s
      else Nothing
    Just _ -> go start (i + 1) stack hasColon acc s

skipQuoted :: Char -> Int -> String -> Maybe Int
skipQuoted quote = go
  where
  go i s = case CodeUnits.charAt i s of
    Nothing -> Nothing
    Just '\\' -> if isJust (CodeUnits.charAt (i + 1) s) then go (i + 2) s else Nothing
    Just c | c == quote -> Just (i + 1)
    Just _ -> go (i + 1) s

isIdentChar :: Char -> Boolean
isIdentChar c =
  (c >= 'a' && c <= 'z')
    || (c >= 'A' && c <= 'Z')
    || (c >= '0' && c <= '9')
    || c == '_'
    || c == '\''
