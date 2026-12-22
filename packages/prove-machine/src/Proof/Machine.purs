-- | Checks of state machines, such as reducers. `purs-prove` tries every action in
-- | every state an `EveryState` in this project can reach, for as long as there are
-- | new states.
module Proof.Machine
  ( EveryState(..)
  , againAndAgain
  , always
  , canReach
  , canonical
  , eachStep
  , everyState
  , eventually
  , fair
  , follows
  , leadsTo
  , module Exports
  , onlyWhile
  , settles
  , stopsOnlyWhen
  , stronglyFair
  ) where

import Prelude

import Data.Array (any, elem)
import Effect (Effect)
import Proof.Machine.Diagram (Trace, Transition, counterexample, escapeMermaid, findTrace, stateGraph, stateGraphWith, traceDiagram) as Exports
import Proof.Machine.Search (Machine, Result, Rule(..), Settings, search)
import Proof.Machine.Search (Machine, Rule) as Exports
import Proof.Machine.Values (class Values, Bounds, small, values, valuesFrom) as Exports

-- | What `purs-prove` calls.
newtype EveryState = EveryState (Settings -> Effect Result)

-- | States that are equal count as one, so the `Ord` instance has to tell apart
-- | everything that matters.
everyState :: forall state action. Ord state => Show state => Show action => Machine state action -> Array (Rule state action) -> EveryState
everyState machine rules = EveryState (search machine rules)

-- | True in every state.
always :: forall state action. String -> (state -> Boolean) -> Rule state action
always = Always

-- | True for every step: the state before, the action, and the state after.
eachStep :: forall state action. String -> (state -> action -> state -> Boolean) -> Rule state action
eachStep name = EachStep name (const true)

-- | It does nothing that a simpler machine, its design, doesn't allow. The function says
-- | which state of the design each state stands for. Every step then has to be one that
-- | an action of the design can take too, or leave the design's state as it is.
-- |
-- | What is `always` true of the design is then true here as well. That it gets anywhere
-- | isn't part of this, so that needs an `eventually`.
follows :: forall state action simple design. Eq simple => String -> Machine simple design -> (state -> simple) -> Rule state action
follows name design toDesign = EachStep ("following " <> name) (\state -> elem (toDesign state) design.start) \before _ after ->
  allowed (toDesign before) (toDesign after)
  where
  allowed before after = before == after || any (\action -> design.step before action == after) design.actions

-- | True in every state in which no action is possible. Anywhere else it would be stuck.
stopsOnlyWhen :: forall state action. String -> (state -> Boolean) -> Rule state action
stopsOnlyWhen = StopsOnlyWhen

-- | True in at least one state. This shows that a check gets to what it is about.
canReach :: forall state action. String -> (state -> Boolean) -> Rule state action
canReach = CanReach

-- | Becomes true at some point, whatever happens. See `fair`.
eventually :: forall state action. String -> (state -> Boolean) -> Rule state action
eventually = Eventually

-- | Whenever the first is true, the second is true then or later. See `fair`.
leadsTo :: forall state action. String -> (state -> Boolean) -> (state -> Boolean) -> Rule state action
leadsTo = LeadsTo

-- | However long it runs, it becomes true again. See `fair`.
againAndAgain :: forall state action. String -> (state -> Boolean) -> Rule state action
againAndAgain name = leadsTo name (const true)

-- | From some point on it stays true. See `fair`.
settles :: forall state action. String -> (state -> Boolean) -> Rule state action
settles = Settles

-- | Unless something says so, no action ever has to happen, and then nothing has to
-- | happen eventually. This says that one of these actions happens at some point, if
-- | from then on there is always one that is possible.
-- |
-- | Only say this about what really goes on by itself, such as a worker, and not about
-- | what a user does.
fair :: forall state action. (action -> Boolean) -> Rule state action
fair = Fair

-- | Like `fair`, also when these actions become impossible in between, as long as one
-- | is possible again and again.
stronglyFair :: forall state action. (action -> Boolean) -> Rule state action
stronglyFair = StronglyFair

-- | Doesn't go on from states where this is false, for machines that have no end of
-- | states. What happens after those isn't checked.
onlyWhile :: forall state action. (state -> Boolean) -> Rule state action
onlyWhile = OnlyWhile

-- | Maps equivalent states to a single canonical representative, collapsing symmetric
-- | states such as interchangeable workers, users, or IDs during search.
-- |
-- | The function must preserve every checked property and transition equivalence
-- | (including which fairness groups are enabled and taken). A check fails if a rule says
-- | something else about a state and what stands for it, but it can't see everything: don't use
-- | this if steps from the two lead to different ends, or if `fair` tells apart what this
-- | doesn't.
canonical :: forall state action. (state -> state) -> Rule state action
canonical = Canonical
