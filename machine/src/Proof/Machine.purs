-- | Checks of state machines, such as reducers. `purs-prove` tries every action in
-- | every state an `EveryState` in this project can reach, for as long as there are
-- | new states.
module Proof.Machine
  ( EveryState
  , Machine
  , Rule
  , againAndAgain
  , always
  , canReach
  , eachStep
  , everyState
  , eventually
  , fair
  , follows
  , leadsTo
  , module Values
  , onlyWhile
  , settles
  , stopsOnlyWhen
  , stronglyFair
  ) where

import Prelude

import Data.Array (any, elem)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Effect.Ref as Ref
import Proof.Machine.Values (class Values, Bounds, small, values, valuesFrom) as Values

-- | What `step` does with an action that isn't possible in a state is to return the
-- | same state. That doesn't count as a step.
-- |
-- | Everything that can happen has to be an action, also what comes from the outside,
-- | such as an answer or a timeout.
type Machine state action =
  { start :: Array state
  , actions :: Array action
  , step :: state -> action -> state
  }

newtype EveryState = EveryState (forall r. (forall state action. Checked state action -> r) -> r)

-- | What explore/machine.mjs gets.
type Checked state action =
  { start :: Array state
  , actions :: Array action
  , step :: state -> action -> state
  , rules :: Array (Rule state action)
  , showState :: state -> String
  , showAction :: action -> String
  -- | Makes a function that numbers states from 0. Equal states get the same number.
  , numbering :: Effect (state -> Effect Int)
  }

newtype Rule state action = Rule
  { kind :: String
  , name :: String
  , state :: state -> Boolean
  , since :: state -> Boolean
  , step :: state -> action -> state -> Boolean
  , action :: action -> Boolean
  -- | What to show of a state besides itself.
  , view :: state -> String
  }

-- | States that are equal count as one, so the `Ord` instance has to tell apart
-- | everything that matters.
everyState :: forall state action. Ord state => Show state => Show action => Machine state action -> Array (Rule state action) -> EveryState
everyState { start, actions, step } rules = EveryState \use -> use
  { start, actions, step, rules, showState: show, showAction: show, numbering }
  where
  numbering = do
    known <- Ref.new Map.empty
    pure \state -> do
      numbers <- Ref.read known
      case Map.lookup state numbers of
        Just n -> pure n
        Nothing -> do
          let n = Map.size numbers
          Ref.write (Map.insert state n numbers) known
          pure n

rule :: forall state action. String -> String -> (state -> Boolean) -> Rule state action
rule kind name state = Rule { kind, name, state, since: const true, step: \_ _ _ -> true, action: const false, view: const "" }

-- | True in every state.
always :: forall state action. String -> (state -> Boolean) -> Rule state action
always = rule "always"

-- | True for every step: the state before, the action, and the state after.
eachStep :: forall state action. String -> (state -> action -> state -> Boolean) -> Rule state action
eachStep name step = case rule "eachStep" name (const true) of
  Rule r -> Rule r { step = step }

-- | It does nothing that a simpler machine, its design, doesn't allow. The function says
-- | which state of the design each state stands for. Every step then has to be one that
-- | an action of the design can take too, or leave the design's state as it is.
-- |
-- | What is `always` true of the design is then true here as well. That it gets anywhere
-- | isn't part of this, so that needs an `eventually`.
follows :: forall state action simple design. Eq simple => Show simple => String -> Machine simple design -> (state -> simple) -> Rule state action
follows name design toDesign = case rule "follows" name (\state -> elem (toDesign state) design.start) of
  Rule r -> Rule r { step = \before _ after -> allowed (toDesign before) (toDesign after), view = show <<< toDesign }
  where
  allowed before after = before == after || any (\action -> design.step before action == after) design.actions

-- | True in every state in which no action is possible. Anywhere else it would be stuck.
stopsOnlyWhen :: forall state action. String -> (state -> Boolean) -> Rule state action
stopsOnlyWhen = rule "stopsOnlyWhen"

-- | True in at least one state. This shows that a check gets to what it is about.
canReach :: forall state action. String -> (state -> Boolean) -> Rule state action
canReach = rule "canReach"

-- | Becomes true at some point, whatever happens. See `fair`.
eventually :: forall state action. String -> (state -> Boolean) -> Rule state action
eventually = rule "eventually"

-- | Whenever the first is true, the second is true then or later. See `fair`.
leadsTo :: forall state action. String -> (state -> Boolean) -> (state -> Boolean) -> Rule state action
leadsTo name since state = case rule "leadsTo" name state of
  Rule r -> Rule r { since = since }

-- | However long it runs, it becomes true again. See `fair`.
againAndAgain :: forall state action. String -> (state -> Boolean) -> Rule state action
againAndAgain name = leadsTo name (const true)

-- | From some point on it stays true. See `fair`.
settles :: forall state action. String -> (state -> Boolean) -> Rule state action
settles = rule "settles"

-- | Unless something says so, no action ever has to happen, and then nothing has to
-- | happen eventually. This says that one of these actions happens at some point, if
-- | from then on there is always one that is possible.
-- |
-- | Only say this about what really goes on by itself, such as a worker, and not about
-- | what a user does.
fair :: forall state action. (action -> Boolean) -> Rule state action
fair = fairness "fair"

-- | Like `fair`, also when these actions become impossible in between, as long as one
-- | is possible again and again.
stronglyFair :: forall state action. (action -> Boolean) -> Rule state action
stronglyFair = fairness "stronglyFair"

fairness :: forall state action. String -> (action -> Boolean) -> Rule state action
fairness kind action = case rule kind "" (const true) of
  Rule r -> Rule r { action = action }

-- | Doesn't go on from states where this is false, for machines that have no end of
-- | states. What happens after those isn't checked.
onlyWhile :: forall state action. (state -> Boolean) -> Rule state action
onlyWhile = rule "onlyWhile" ""
