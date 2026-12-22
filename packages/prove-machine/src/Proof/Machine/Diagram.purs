-- | Pure helpers for rendering reachable state graphs and counterexample traces
-- | (including liveness lassos) as Mermaid flowcharts.
module Proof.Machine.Diagram
  ( Trace
  , Transition
  , counterexample
  , escapeMermaid
  , findTrace
  , stateGraph
  , stateGraphWith
  , traceDiagram
  ) where

import Prelude

import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Data.Array (all, any, elem, filter, head, last, length, mapMaybe, mapWithIndex, nub, null)
import Data.Array.ST as STArray
import Data.Either (Either(..))
import Data.Foldable (for_)
import Data.List (List(..), toUnfoldable, (:))
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust, isNothing, maybe)
import Data.String (Pattern(..), Replacement(..), joinWith, replaceAll)
import Data.Traversable (traverse)
import Effect.Exception (Error, message, try)
import Effect.Unsafe (unsafePerformEffect)
import Proof.Machine.Forever (at, lasso)
import Proof.Machine.Forever as Forever
import Proof.Machine.Search (Machine, Rule(..), canonicalize, disagreement)
import Unsafe.Reference (unsafeRefEq)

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

type Seen state = { state :: state, back :: Maybe Forever.Step }

-- | Escapes special characters (quotes, newlines, brackets, pipes, angle brackets,
-- | and `#`) so node and edge labels parse cleanly in Mermaid flowcharts.
escapeMermaid :: String -> String
escapeMermaid =
  replaceAll (Pattern "\r") (Replacement "<br/>")
    <<< replaceAll (Pattern "\n") (Replacement "<br/>")
    <<< replaceAll (Pattern "\r\n") (Replacement "<br/>")
    <<< replaceAll (Pattern "|") (Replacement "#124;")
    <<< replaceAll (Pattern ")") (Replacement "#41;")
    <<< replaceAll (Pattern "(") (Replacement "#40;")
    <<< replaceAll (Pattern "}") (Replacement "#125;")
    <<< replaceAll (Pattern "{") (Replacement "#123;")
    <<< replaceAll (Pattern "]") (Replacement "#93;")
    <<< replaceAll (Pattern "[") (Replacement "#91;")
    <<< replaceAll (Pattern ">") (Replacement "#62;")
    <<< replaceAll (Pattern "<") (Replacement "#60;")
    <<< replaceAll (Pattern "\"") (Replacement "#quot;")
    <<< replaceAll (Pattern "#") (Replacement "#35;")

-- | Renders a machine's reachable state graph (bounded by at most `limit` states) as
-- | a Mermaid `flowchart TD`, marking start states and states failing `always`,
-- | start `eachStep`, or `stopsOnlyWhen` rules, or in which an action throws.
stateGraph :: forall state action. Ord state => Show state => Show action => Int -> Machine state action -> Array (Rule state action) -> String
stateGraph limit = stateGraphWith { limit, failing: const false }

-- | Like `stateGraph`, also marking states where `failing` is true.
stateGraphWith :: forall state action. Ord state => Show state => Show action => { limit :: Int, failing :: state -> Boolean } -> Machine state action -> Array (Rule state action) -> String
stateGraphWith { limit, failing } machine rules = joinWith "\n" lines
  where
  canon = canonicalize rules
  actions = mapWithIndex (\nth action -> { nth, action }) machine.actions

  explored = ST.run do
    known <- STRef.new Map.empty
    states <- STArray.new
    starts <- STArray.new
    edges <- STArray.new
    stuck <- STArray.new
    thrown <- STArray.new
    truncated <- STRef.new false
    let
      addState state = do
        numbers <- STRef.read known
        case Map.lookup state numbers of
          Just n -> pure (Just n)
          Nothing -> do
            let n = Map.size numbers
            if n >= limit then do
              _ <- STRef.write true truncated
              pure Nothing
            else do
              _ <- STRef.write (Map.insert state n numbers) known
              _ <- STArray.push state states
              pure (Just n)
    when (limit <= 0 && not (null machine.start)) do
      void (STRef.write true truncated)
    when (limit > 0) do
      ST.foreach machine.start \raw -> do
        let st = canon raw
        numbers <- STRef.read known
        let already = Map.member st numbers
        addState st >>= case _ of
          Just n -> unless already (void (STArray.push n starts))
          Nothing -> pure unit
      nth <- STRef.new 0
      ST.while ((<) <$> STRef.read nth <*> STArray.length states) do
        from <- STRef.read nth
        _ <- STRef.write (from + 1) nth
        STArray.peek from states >>= case _ of
          Just state | all (goesOnFrom state) rules -> do
            hasStep <- STRef.new false
            ST.foreach actions \{ nth: act, action } -> do
              case stepped machine state action of
                Left _ -> do
                  _ <- STRef.write true hasStep
                  void (STArray.push from thrown)
                Right after -> unless (unsafeRefEq after state || after == state) do
                  _ <- STRef.write true hasStep
                  addState (canon after) >>= case _ of
                    Just to -> void (STArray.push { from, action: act, to } edges)
                    Nothing -> pure unit
            moved <- STRef.read hasStep
            unless moved (void (STArray.push from stuck))
          _ -> pure unit
    { states: _, starts: _, edges: _, stuck: _, thrown: _, truncated: _ }
      <$> STArray.unsafeFreeze states
      <*> STArray.unsafeFreeze starts
      <*> STArray.unsafeFreeze edges
      <*> STArray.unsafeFreeze stuck
      <*> STArray.unsafeFreeze thrown
      <*> STRef.read truncated

  isFailing n st =
    failing st
      || elem n explored.thrown
      || any alwaysBroken rules
      || (elem n explored.starts && any startBroken rules)
      || (elem n explored.stuck && any stopBroken rules)
    where
    alwaysBroken = case _ of
      Always _ holds -> not (holds st)
      _ -> false
    startBroken = case _ of
      EachStep _ holds _ -> not (holds st)
      _ -> false
    stopBroken = case _ of
      StopsOnlyWhen _ holds -> not (holds st)
      _ -> false

  failingIds = explored.states # mapWithIndex (\n st -> if isFailing n st then Just n else Nothing) # mapMaybe identity

  header =
    [ "flowchart TD" ]
      <> if explored.truncated then [ "  %% truncated at " <> show (max 0 limit) <> " states" ] else []

  nodeLines = explored.states # mapWithIndex \n st ->
    "  s" <> show n <> "[\"" <> escapeMermaid (show st) <> "\"]"

  edgeLines = explored.edges <#> \{ from, action, to } ->
    "  s" <> show from <> " -->|\"" <> escapeMermaid (show (at machine.actions action)) <> "\"| s" <> show to

  startLines =
    if null explored.starts then []
    else
      [ "  classDef start stroke-width:3px"
      , "  class " <> joinWith "," (map (\n -> "s" <> show n) explored.starts) <> " start"
      ]

  failingLines =
    if null failingIds then []
    else
      [ "  classDef failing fill:#fce8e6,stroke:#c5221f,stroke-width:2px"
      , "  class " <> joinWith "," (map (\n -> "s" <> show n) failingIds) <> " failing"
      ]

  lines = header <> nodeLines <> edgeLines <> startLines <> failingLines

-- | Finds the first failing counterexample trace or liveness lasso within `limit` states. If
-- | there is none, but there are more states, it says so on the left. It doesn't look at
-- | `canReach`, as no trace shows that something is never reached.
findTrace :: forall state action. Ord state => Machine state action -> Array (Rule state action) -> Int -> Either String (Maybe (Trace state action))
findTrace machine rules limit = ST.run do
  known <- STRef.new Map.empty
  seen <- STArray.new :: _ (STArray.STArray _ (Seen state))
  graph <- STArray.new
  found <- STRef.new (Nothing :: Maybe (Trace state action))
  let
    canon = canonicalize rules
    actions = mapWithIndex (\nth action -> { nth, action }) machine.actions
    groups = rules # mapMaybe case _ of
      Fair has -> Just { strong: false, has: at (map has machine.actions) }
      StronglyFair has -> Just { strong: true, has: at (map has machine.actions) }
      _ -> Nothing

    recordTrace trace = STRef.read found >>= case _ of
      Nothing -> void (STRef.write (Just trace) found)
      Just _ -> pure unit

    toStep allSeen { from, action, to } =
      { from: (at allSeen from).state
      , action: at machine.actions action
      , to: (at allSeen to).state
      }

    visit back state = do
      numbers <- STRef.read known
      case Map.lookup state numbers of
        Just n -> pure n
        Nothing -> do
          let n = Map.size numbers
          _ <- STRef.write (Map.insert state n numbers) known
          _ <- STArray.push { state, back: back n } seen
          _ <- STArray.push Nothing graph
          ST.foreach rules case _ of
            Always name holds | not (holds state) -> do
              ok <- isNothing <$> STRef.read found
              when ok do
                allSeen <- STArray.freeze seen
                let
                  path = pathTo allSeen n
                  startIdx = maybe n _.from (head path)
                recordTrace
                  { reason: show name <> " doesn't hold:"
                  , start: (at allSeen startIdx).state
                  , steps: map (toStep allSeen) path
                  , cycle: Nothing
                  }
            _ -> pure unit
          pure n

  ST.foreach machine.start \raw -> do
    ok <- isNothing <$> STRef.read found
    when ok do
      let st = canon raw
      for_ (disagreement true rules raw) \reason -> recordTrace { reason, start: raw, steps: [], cycle: Nothing }
      _ <- visit (const Nothing) st
      ST.foreach rules case _ of
        EachStep name holds _ | not (holds st) -> do
          still <- isNothing <$> STRef.read found
          when still $ recordTrace
            { reason: show name <> " doesn't hold at the start:"
            , start: st
            , steps: []
            , cycle: Nothing
            }
        _ -> pure unit

  nth <- STRef.new 0
  ST.while ((\f i len -> isNothing f && i < len && len <= limit) <$> STRef.read found <*> STRef.read nth <*> STArray.length seen) do
    from <- STRef.read nth
    _ <- STRef.write (from + 1) nth
    STArray.peek from seen >>= case _ of
      Just { state } | all (goesOnFrom state) rules -> do
        steps <- STArray.new
        ST.foreach actions \{ nth: act, action } -> do
          ok <- isNothing <$> STRef.read found
          when ok do
            let
              -- For what goes wrong in this step.
              lastStep reason to = do
                allSeen <- STArray.freeze seen
                let path = pathTo allSeen from
                recordTrace
                  { reason
                  , start: (at allSeen (maybe from _.from (head path))).state
                  , steps: map (toStep allSeen) path <> [ { from: state, action, to } ]
                  , cycle: Nothing
                  }
            case stepped machine state action of
              Left error -> lastStep ("fails with \"" <> message error <> "\" in the last step:") state
              Right after -> unless (unsafeRefEq after state || after == state) do
                for_ (disagreement false rules after) \reason -> lastStep reason after
                to <- visit (Just <<< { from, action: act, to: _ }) (canon after)
                ST.foreach rules case _ of
                  EachStep name _ holds | not (holds state action after) -> lastStep (show name <> " doesn't hold for the last step:") after
                  _ -> pure unit
                void (STArray.push { from, action: act, to } steps)
        still <- isNothing <$> STRef.read found
        when still do
          possible <- STArray.unsafeFreeze steps
          _ <- STArray.poke from (Just possible) graph
          when (null possible) $ ST.foreach rules case _ of
            StopsOnlyWhen name holds | not (holds state) -> do
              still' <- isNothing <$> STRef.read found
              when still' do
                allSeen <- STArray.freeze seen
                let
                  path = pathTo allSeen from
                  startIdx = maybe from _.from (head path)
                recordTrace
                  { reason: "no action is possible any more, but " <> show name <> " doesn't hold:"
                  , start: (at allSeen startIdx).state
                  , steps: map (toStep allSeen) path
                  , cycle: Nothing
                  }
            _ -> pure unit
      _ -> pure unit

  still <- isNothing <$> STRef.read found
  when still do
    allSeen <- STArray.unsafeFreeze seen
    allSteps <- STArray.unsafeFreeze graph
    let
      every = mapWithIndex const allSeen
      starts = filter (\n -> isNothing (at allSeen n).back) every
      goesOn n = isJust (at allSteps n)
      fromLasso reason { state, way, round } =
        let
          entry = maybe state _.from (head way)
          prefix = pathTo allSeen entry <> way
          startIdx = maybe entry _.from (head prefix)
        in
          { reason: reason <> case round of
              Nothing -> "it can stop here:"
              Just _ -> "this can go on forever:"
          , start: (at allSeen startIdx).state
          , steps: map (toStep allSeen) prefix
          , cycle: map (map (toStep allSeen)) round
          }
      checkLiveness name what spec = do
        ok <- isNothing <$> STRef.read found
        when ok case lasso allSteps groups spec of
          Nothing -> pure unit
          Just l -> recordTrace (fromLasso (show name <> " may never " <> what <> " true, because ") l)
    ST.foreach rules case _ of
      Eventually name holds -> do
        let good = map (holds <<< _.state) allSeen
        checkLiveness name "become" { from: starts, inside: \n -> goesOn n && not (at good n), needed: const true }
      LeadsTo name since holds -> do
        let good = map (holds <<< _.state) allSeen
        checkLiveness name "become" { from: filter (\n -> since (at allSeen n).state) every, inside: \n -> goesOn n && not (at good n), needed: const true }
      Settles name holds -> do
        let good = map (holds <<< _.state) allSeen
        checkLiveness name "stay" { from: starts, inside: goesOn, needed: not <<< at good }
      _ -> pure unit
  first <- STRef.read found
  tried <- STRef.read nth
  all <- STArray.length seen
  pure case first of
    Nothing | tried < all -> Left ("nothing is wrong with the first " <> show tried <> " states, but there are more")
    _ -> Right first

-- | Renders a counterexample trace or liveness lasso as a Mermaid `flowchart TD`.
-- | Prefix transitions use normal arrows (`-->`) and repeating cycle transitions
-- | use thick highlighted arrows (`==>`). Steps are numbered with a colon, as Mermaid can take
-- | `1. ` for a list.
traceDiagram :: forall state action. Ord state => Show state => Show action => Trace state action -> String
traceDiagram trace = joinWith "\n" lines
  where
  indexed = ST.run do
    ids <- STRef.new Map.empty
    nodes <- STArray.new
    let
      intern st = do
        m <- STRef.read ids
        case Map.lookup st m of
          Just n -> pure n
          Nothing -> do
            let n = Map.size m
            _ <- STRef.write (Map.insert st n m) ids
            _ <- STArray.push st nodes
            pure n
      internStep { from, action, to } = do
        f <- intern from
        t <- intern to
        pure { from: f, action, to: t }
    startId <- intern trace.start
    prefix <- traverse internStep trace.steps
    cycleSteps <- traverse (traverse internStep) trace.cycle
    allNodes <- STArray.unsafeFreeze nodes
    pure { startId, prefix, cycleSteps, allNodes }

  header =
    [ "flowchart TD" ]
      <> if trace.reason == "" then [] else [ "  %% " <> singleLine trace.reason ]

  nodeLines = indexed.allNodes # mapWithIndex \n st ->
    "  s" <> show n <> "[\"" <> escapeMermaid (show st) <> "\"]"

  prefixEdges = indexed.prefix # mapWithIndex \idx { from, action, to } ->
    "  s" <> show from <> " -->|\"" <> show (idx + 1) <> ": " <> escapeMermaid (show action) <> "\"| s" <> show to

  offset = length indexed.prefix

  cycleEdges = case indexed.cycleSteps of
    Nothing -> []
    Just loop -> loop # mapWithIndex \idx { from, action, to } ->
      "  s" <> show from <> " ==>|\"" <> show (offset + idx + 1) <> ": " <> escapeMermaid (show action) <> "\"| s" <> show to

  styleLines = case indexed.cycleSteps of
    Nothing ->
      let
        failId = maybe indexed.startId _.to (last indexed.prefix)
      in
        [ "  classDef start stroke-width:3px"
        , "  classDef failing fill:#fce8e6,stroke:#c5221f,stroke-width:2px"
        , "  class s" <> show indexed.startId <> " start"
        , "  class s" <> show failId <> " failing"
        ]
    Just loop ->
      let
        cycleIds = nub (loop >>= \{ from, to } -> [ from, to ])
        cycleClass =
          if null cycleIds then []
          else [ "  class " <> joinWith "," (map (\n -> "s" <> show n) cycleIds) <> " cycle" ]
        linkStyles = loop # mapWithIndex \idx _ ->
          "  linkStyle " <> show (offset + idx) <> " stroke:#b06000,stroke-width:3px"
      in
        [ "  classDef start stroke-width:3px"
        , "  classDef cycle fill:#fef7e0,stroke:#b06000,stroke-width:2px"
        , "  class s" <> show indexed.startId <> " start"
        ] <> cycleClass <> linkStyles

  lines = header <> nodeLines <> prefixEdges <> cycleEdges <> styleLines

-- | Finds the first failing counterexample trace or liveness lasso (within `limit`
-- | states) and renders it as a Mermaid `flowchart TD`. See `findTrace`.
counterexample :: forall state action. Ord state => Show state => Show action => Int -> Machine state action -> Array (Rule state action) -> Either String (Maybe String)
counterexample limit machine rules = map (map traceDiagram) (findTrace machine rules limit)

-- | What a step leads to, or what it throws.
stepped :: forall state action. Machine state action -> state -> action -> Either Error state
stepped machine state action = unsafePerformEffect $ try do
  -- It isn't called before `try` runs this.
  _ <- pure unit
  pure (machine.step state action)

goesOnFrom :: forall state action. state -> Rule state action -> Boolean
goesOnFrom state = case _ of
  OnlyWhile holds -> holds state
  _ -> true

pathTo :: forall state. Array (Seen state) -> Int -> Array Forever.Step
pathTo allSeen = toUnfoldable <<< go Nil
  where
  go after n = case (at allSeen n).back of
    Just step -> go (step : after) step.from
    Nothing -> after

singleLine :: String -> String
singleLine =
  replaceAll (Pattern "\r") (Replacement " ")
    <<< replaceAll (Pattern "\n") (Replacement " ")
    <<< replaceAll (Pattern "\r\n") (Replacement " ")
