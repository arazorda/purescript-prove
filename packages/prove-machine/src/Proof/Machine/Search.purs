-- | Tries every action in every state a machine can reach, breadth first, so that the first
-- | broken rule it finds is also the one with the fewest steps. Rules about what happens
-- | eventually need the whole graph, so they are looked at after that.
-- |
-- | Machines with too many states are tried in part. States it hasn't gone on from are then
-- | treated as if nothing was known about them, so what it finds is still right.
module Proof.Machine.Search (Machine, Result, Rule(..), Settings, canonicalize, changes, disagreement, search, findTrace, Trace, Transition) where

import Prelude

import Control.Alt ((<|>))
import Control.Monad.Rec.Class (Step(..), tailRecM)
import Control.Monad.ST.Global (Global, toEffect)
import Data.Array (all, any, catMaybes, deleteAt, drop, dropWhile, filter, find, findMap, head, index, length, mapMaybe, mapWithIndex, null, take, takeWhile)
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
import Effect.Unsafe (unsafePerformEffect)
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
type Result = { verdict :: String, text :: String, reason :: String, discovered :: Int, expanded :: Int }

-- | A state, and the step that first led to it. Those it starts in have none.
type Seen state = { state :: state, back :: Maybe Forever.Step }

-- | A single transition from one state to another via an action.
type Transition state action =
  { from :: state
  , action :: action
  , to :: state
  }

-- | A failing counterexample path from a start state, optionally ending in a
-- | repeating liveness cycle (lasso).
type Trace state action =
  { reason :: String
  , start :: state
  , steps :: Array (Transition state action)
  , cycle :: Maybe (Array (Transition state action))
  }

data Line state = Took Int state | Note String | Again

type Broken state = { why :: String, start :: state, lines :: Array (Line state) }

-- | How far a random run goes.
longest :: Int
longest = 300

search :: forall state action. Ord state => Show state => Show action => Machine state action -> Array (Rule state action) -> Settings -> Effect Result
search machine rules settings = _.result <$> runSearch show show machine rules settings

-- | The same traversal as search. An unreachable goal has no single
-- | counterexample path, so canReach doesn't participate here.
findTrace :: forall state action. Ord state => Machine state action -> Array (Rule state action) -> Int -> Either String (Maybe (Trace state action))
findTrace machine rules limit = unsafePerformEffect do
  { result, failure } <- runSearch (const "") (const "") machine (filter isTraceable rules) { limit, samples: 0, seed: 1 }
  pure case failure of
    Nothing | result.reason == "limit" -> Left result.text
    _ -> Right (map trace failure)
  where
  isTraceable (CanReach _ _) = false
  isTraceable _ = true
  trace { why, start, lines } =
    let
      step from = case _ of
        Took action to -> { accum: to, value: Just { from, action: at machine.actions action, to } }
        _ -> { accum: from, value: Nothing }
      prefix = takeWhile (not <<< again) lines
      path = mapAccumL step start prefix
      rest = drop (length prefix) lines
      cycle = if null rest then Nothing else Just (catMaybes (mapAccumL step path.accum rest).value)
    in
      { reason: why, start, steps: catMaybes path.value, cycle }
  again Again = true
  again _ = false

runSearch :: forall state action. Ord state => (state -> String) -> (action -> String) -> Machine state action -> Array (Rule state action) -> Settings -> Effect { result :: Result, failure :: Maybe (Broken state) }
runSearch showState showAction machine rules { limit, samples, seed } = do
  -- The `CanReach` rules that haven't come up yet, in any run.
  goals <- Ref.new $ rules # mapMaybe case _ of
    CanReach name holds -> Just { name, holds }
    _ -> Nothing
  visits <- Ref.new 0
  completed <- Ref.new 0
  truncated <- Ref.new false
  broken <- early \fail -> do
    -- Abort a partial expansion before publishing its outgoing edges. The
    -- liveness pass treats an absent adjacency list as unknown.
    run <- newRun goals fail (Just { visits, completed, truncated })
    run.exhaust
    when live run.last
  discovered <- Ref.read visits
  expanded <- Ref.read completed
  more <- Ref.read truncated
  missing <- head <$> Ref.read goals
  let
    amount = count discovered "state"
    finish verdict reason text failure = pure { result: { verdict, reason, text, discovered, expanded }, failure }
    failed b = finish "failed" "counterexample" (described b) (Just b)
  case broken, missing of
    Just b, _ -> failed b
    _, Just { name } | not more -> finish "failed" "unreachable" (show name <> " is true in none of the " <> amount) Nothing
    _, _ | not more -> finish "checked" "checked" amount Nothing
    _, _ | samples <= 0 -> finish "failed" "limit" ("not finished: reached " <> amount <> ", fully expanded " <> show expanded <> ". Give it fewer actions, limit it with onlyWhile, raise --states, or try --samples") Nothing
    _, _ -> do
      found <- sample goals
      unseen <- head <$> Ref.read goals
      let every = amount <> " and " <> count samples "random run"
      case found, unseen of
        Just b, _ -> failed b
        _, Just { name } -> finish "failed" "limit" (show name <> " hasn't been true in " <> every <> ", but there are more states") Nothing
        _, _ -> finish "sampled" "sampled" every Nothing
  where
  live = any
    ( case _ of
        Eventually _ _ -> true
        LeadsTo _ _ _ -> true
        Settles _ _ -> true
        _ -> false
    )
    rules
  symmetric = any
    ( case _ of
        Canonical _ -> true
        _ -> false
    )
    rules
  actions = mapWithIndex (\nth action -> { nth, action }) machine.actions

  -- Starts with nothing seen. `fail` ends it.
  newRun goals fail budget = do
    stop <- Ref.new (pure unit :: Effect Unit)
    let retain = live || isNothing budget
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
        fail { why, start: (at all start).state, lines: stepsIn all path <> more all }

      -- The number of a state.
      visit back state = do
        numbers <- Ref.read known
        let key = if symmetric then canon state else state
        case Map.lookup key numbers of
          Just n -> pure n
          Nothing -> do
            let n = Map.size numbers
            for_ budget \b -> do
              when (n >= limit) (join (Ref.read stop))
              Ref.write (n + 1) b.visits
            Ref.write (Map.insert key n numbers) known
            void (toEffect (STArray.push { state, back: back n } seen))
            when retain (void (toEffect (STArray.push Nothing graph)))
            foreachE rules case _ of
              Always name holds | not (holds state) -> broken (show name <> " doesn't hold:") n mempty
              _ -> pure unit
            Ref.modify_ (filter (\goal -> not (goal.holds state))) goals
            pure n

      begin state = do
        when symmetric $ for_ (disagreement true rules state) \why -> fail { why, start: state, lines: [] }
        n <- visit (const Nothing) state
        foreachE rules case _ of
          EachStep name holds _ | not (holds state) -> broken (show name <> " doesn't hold at the start:") n mempty
          _ -> pure unit
        pure n

      stepsFrom n = fold <<< join <$> toEffect (STArray.peek n graph)

      -- Tries every action in a state.
      expand from = toEffect (STArray.peek from seen) >>= maybe (pure unit) \{ state } -> do
        before <- if retain then toEffect (STArray.peek from graph) else pure (Just Nothing)
        case before of
          Just Nothing | all (goesOnFrom state) rules -> do
            steps <- toEffect STArray.new
            foreachE actions \{ nth, action } -> do
              -- It isn't called before `try` runs this.
              result <- try do
                _ <- pure unit
                pure (machine.step state action)
              case result of
                Left error -> broken ("fails with \"" <> message error <> "\" in the last step:") from (const [ Took nth state ])
                -- Most often it is the very same one, which is quicker to see.
                Right after | unsafeRefEq after state || after == state -> pure unit
                Right after -> do
                  when symmetric $ for_ (disagreement false rules after) \why -> broken why from (const [ Took nth after, Note (showState after) ])
                  to <- visit (Just <<< { from, action: nth, to: _ }) after
                  let step = { from, action: nth, to }
                  foreachE rules case _ of
                    EachStep name _ holds | not (holds state action after) -> broken (show name <> " doesn't hold for the last step:") from (const [ Took nth after, Note (changes (showState state) (showState after)) ])
                    _ -> pure unit
                  whenM (if retain then pure true else (_ == 0) <$> toEffect (STArray.length steps))
                    (void (toEffect (STArray.push step steps)))
            possible <- toEffect (STArray.unsafeFreeze steps)
            when retain (void (toEffect (STArray.poke from (Just possible) graph)))
            for_ budget \b -> Ref.modify_ (_ + 1) b.completed
            when (null possible) $ foreachE rules case _ of
              StopsOnlyWhen name holds | not (holds state) -> broken ("no action is possible any more, but " <> show name <> " doesn't hold:") from mempty
              _ -> pure unit
          _ -> pure unit

      exhaust = do
        stopped <- early \halt -> do
          Ref.write (halt unit) stop
          foreachE machine.start (void <<< begin)
          0 # tailRecM \n -> do
            size <- toEffect (STArray.length seen)
            if n < size then Loop (n + 1) <$ expand n else pure (Done unit)
        for_ budget \b -> Ref.write (isJust stopped) b.truncated

      -- Goes from one state to the next, for as long as `choose` takes a step.
      walk start choose = do
        begin start >>= tailRecM \n -> do
          expand n
          maybe (Done unit) (Loop <<< _.to) <$> (choose =<< stepsFrom n)
        when live last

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
          shows explanation { state, way, round } = case round of
            Nothing -> broken (why <> "it can stop here:") start \_ -> stepsIn all way <> hint
            Just again -> broken (why <> "this can go on forever:") start \_ -> stepsIn all way <> [ Again ] <> stepsIn all again
            where
            why = (if symmetric then "Between symmetry classes, " else "") <> explanation
            start = maybe state _.from (head way)
            possible = map (\s -> showAction (at machine.actions s.action)) (fold (at steps state))
            hint = if null possible then [] else [ Note ("Nothing says that it goes on, with " <> joinWith " or " (take 3 possible)) ]
        foreachE rules case _ of
          Eventually name holds -> becomes name starts holds
          LeadsTo name since holds -> becomes name (filter (\n -> since (at all n).state) every) holds
          Settles name holds -> do
            let good = map (holds <<< _.state) all
            never name "stay" { from: starts, inside: goesOn, needed: not <<< at good }
          _ -> pure unit
    pure { exhaust, walk, last }

  canon = canonicalize rules

  goesOnFrom state = case _ of
    OnlyWhile holds -> holds state
    _ -> true

  groups = rules # mapMaybe case _ of
    Fair has -> Just { strong: false, has: at (map has machine.actions) }
    StronglyFair has -> Just { strong: true, has: at (map has machine.actions) }
    _ -> Nothing

  stepsIn all steps = steps >>= \{ from, action, to } -> [ Took action (at all to).state, Note (changes (showState (at all from).state) (showState (at all to).state)) ]

  described { why, start, lines } = joinWith "\n" ([ why, "     " <> showState start ] <> (mapAccumL line 1 lines).value)
  line n = case _ of
    Again -> { accum: n, value: "     And then this, again and again:" }
    Took action _ -> { accum: n + 1, value: "  " <> show n <> ". " <> showAction (at machine.actions action) }
    Note text -> { accum: n, value: "     " <> text }

  -- Goes on at random. Returns the first thing that is wrong, with as few steps as it can.
  sample goals = do
    -- The first ones are small if the seed is.
    state <- Ref.new (applyN lcgNext 5 (mkSeed seed))
    let
      pick :: forall a. Array a -> Effect (Maybe a)
      pick xs = index xs <<< (_ `mod` length xs) <<< unSeed <$> Ref.modify lcgNext state
      walk start choose = early \fail -> newRun goals fail Nothing >>= \run -> run.walk start choose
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
shorten :: forall state. (Array Int -> Effect (Maybe (Broken state))) -> Broken state -> Effect (Broken state)
shorten attempt = tailRecM go <<< { nth: 0, found: _ }
  where
  taken { lines } = lines # mapMaybe case _ of
    Took action _ -> Just action
    _ -> Nothing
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
