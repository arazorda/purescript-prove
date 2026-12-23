-- | Pure helpers for rendering reachable state graphs and counterexample traces
-- | (including liveness lassos) as Mermaid flowcharts.
module Proof.Machine.Diagram
  ( module Search
  , counterexample
  , escapeMermaid
  , stateGraph
  , stateGraphWith
  , traceDiagram
  ) where

import Prelude

import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Data.Array (all, any, elem, last, length, mapMaybe, mapWithIndex, nub, null)
import Data.Array.ST as STArray
import Data.Either (Either(..))
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.String (Pattern(..), Replacement(..), joinWith, replaceAll)
import Data.Traversable (traverse)
import Effect.Exception (Error, try)
import Effect.Unsafe (unsafePerformEffect)
import Proof.Machine.Forever (at)
import Proof.Machine.Search (Machine, Rule(..), canonicalize)
import Proof.Machine.Search (findTrace, Trace, Transition) as Search
import Unsafe.Reference (unsafeRefEq)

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

-- | Renders a counterexample trace or liveness lasso as a Mermaid `flowchart TD`.
-- | Prefix transitions use normal arrows (`-->`) and repeating cycle transitions
-- | use thick highlighted arrows (`==>`). Steps are numbered with a colon, as Mermaid can take
-- | `1. ` for a list.
traceDiagram :: forall state action. Ord state => Show state => Show action => Search.Trace state action -> String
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
counterexample limit machine rules = map (map traceDiagram) (Search.findTrace machine rules limit)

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

singleLine :: String -> String
singleLine =
  replaceAll (Pattern "\r") (Replacement " ")
    <<< replaceAll (Pattern "\n") (Replacement " ")
    <<< replaceAll (Pattern "\r\n") (Replacement " ")
