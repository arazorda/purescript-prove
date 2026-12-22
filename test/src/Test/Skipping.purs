-- | Runs random programs on the real `Aff` in every order, with and without leaving out those
-- | that make no difference. Both have to end in the same ways.
module Test.Skipping where

import Prelude

import Control.Alt ((<|>))
import Control.Parallel (parallel, sequential)
import Data.Array (concat, elem, filter, index, length, replicate, sort)
import Data.DateTime.Instant (unInstant)
import Data.Either (Either)
import Data.Foldable (for_, sum, traverse_)
import Data.Int as Int
import Data.Maybe (Maybe(..), fromMaybe, isJust)
import Data.Number ((%))
import Data.Set (Set)
import Data.Set as Set
import Data.String (Pattern(..), joinWith, stripPrefix, takeWhile, codePointFromChar)
import Data.Time.Duration (Milliseconds(..))
import Data.Traversable (for, sequence, traverse)
import Effect (Effect)
import Effect.Aff (Aff, Error, Fiber, attempt, bracket, delay, error, forkAff, joinFiber, killFiber, supervise, suspendAff)
import Effect.Aff.AVar (AVar)
import Effect.Aff.AVar as AVar
import Effect.Class (liftEffect)
import Effect.Now (now)
import Effect.Random as Random
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, always, anyTime, choose, everyOrder, untilQuiet)
import Proof.Machine.Forever (at)
import Proof.Network (Process, crash, newProcess, start)
import Test.Explorer (explore, unwatched)
import Test.Random (Random, below, chance, newRandom, oneOf)
import Test.Report (equal, holds, report, setting, test)

-- | The numbers say which of two refs, vars or fibers.
data Action
  = Step
  | Change Int
  | Set Int
  | See Int
  | Watch
  | Now
  | Random
  | Choose
  | Quiet
  | Delay Int
  | Put Int
  | Take Int
  | TryTake Int
  | Peek Int
  | Join Int
  | Kill Int
  | Crash
  | Both Body Body
  | Either Body Body
  | Guarded Body
  | Ask Body
  | Fork Body
  | Suspend Body
  | Supervise Body

type Body = Array Action

type Program = { fibers :: Array Body, waits :: Boolean }

instance Show Action where
  show = case _ of
    Step -> "Step"
    Change n -> "Change " <> show n
    Set n -> "Set " <> show n
    See n -> "See " <> show n
    Watch -> "Watch"
    Now -> "Now"
    Random -> "Random"
    Choose -> "Choose"
    Quiet -> "Quiet"
    Delay n -> "Delay " <> show n
    Put n -> "Put " <> show n
    Take n -> "Take " <> show n
    TryTake n -> "TryTake " <> show n
    Peek n -> "Peek " <> show n
    Join n -> "Join " <> show n
    Kill n -> "Kill " <> show n
    Crash -> "Crash"
    Both a b -> "Both " <> show a <> " " <> show b
    Either a b -> "Either " <> show a <> " " <> show b
    Guarded a -> "Guarded " <> show a
    Ask a -> "Ask " <> show a
    Fork a -> "Fork " <> show a
    Suspend a -> "Suspend " <> show a
    Supervise a -> "Supervise " <> show a

main :: Effect Unit
main = report $ test "leaving out orders that make no difference changes no outcome" do
  -- The tests themselves use others too.
  equal "nobody watches" [] (filter (_ `elem` unwatched) [ "Effect.Aff", "Effect.AVar", "Effect.Ref", "Effect.Now", "Effect.Random" ])
  random <- liftEffect (newRandom =<< setting "SEED" 1)
  runs <- liftEffect (setting "RUNS" 400)
  others <- liftEffect (sequence (replicate runs (newProgram random)))
  results <- for ([ timers, crashing, cancelling ] <> others) \program -> do
    every <- outcomes program false
    -- Otherwise there are too many to compare.
    if isJust (stripPrefix (Pattern "not finished") every.text) then pure { all: 0, some: 0 }
    else do
      some <- outcomes program true
      let about = show program <> "\nall: " <> every.text <> "\nsome: " <> some.text
      equal about every.verdict some.verdict
      if every.verdict == "failed" then pure { all: 0, some: 0 }
      else do
        equal about Set.empty (Set.difference every.ends some.ends)
        pure { all: every.orders, some: some.orders }
  let
    compared = length (filter (\r -> r.all > 0) results)
    all = sum (map _.all results)
    some = sum (map _.some results)
  holds ("compared " <> show compared <> " of " <> show runs <> ", " <> show some <> " of " <> show all <> " orders") (compared * 2 > runs && some * 2 < all)

-- | Which of two equal timers comes first depends on which was started first.
timers :: Program
timers = { fibers: [ [ Step, Change 1, Delay 0, Change 0 ], [ Step, Delay 0, See 1, Set 0 ] ], waits: true }

-- | A crash can still kill a step in the process even if the step ran first in another order.
crashing :: Program
crashing = { fibers: [ [ Ask [ Step, Set 0 ] ], [ Crash ] ], waits: true }

-- | What cancels the first `Set` only clashes with the last one. If it comes before the `See`,
-- | that `Set` never happens, so nothing shows that the `See` could have come before it.
cancelling :: Program
cancelling = { fibers: [ [ Either [ Step, Set 0 ] [ Step, See 1 ] ], [ Step, Step, See 0 ], [ Step, Set 1 ] ], waits: true }

newProgram :: Random -> Effect Program
newProgram random = do
  size <- (2 + _) <$> below random 2
  { fibers: _, waits: _ } <$> sequence (replicate size (newBody random true)) <*> chance random 67

newBody :: Random -> Boolean -> Effect Body
newBody random nests = do
  size <- (1 + _) <$> below random 2
  concat <$> sequence (replicate size (waiting =<< chance random 75))
  where
  waiting steps = (\action -> if steps then [ Step, action ] else [ action ]) <$> join (oneOf random (if nests then simple <> nested unit else simple))
  either = below random 2
  simple = map pure [ Watch, Now, Random, Choose, Quiet, Crash ] <> map (_ <$> either) [ Change, Change, Set, See, Delay, Delay, Put, Take, TryTake, Peek, Join, Kill ]
  nested _ = [ Both <$> inner <*> inner, Either <$> inner <*> inner ] <> map (_ <$> inner) [ Guarded, Ask, Fork, Suspend, Supervise ]
    where
    inner = newBody random false

-- | How it can end, and in how many orders.
outcomes :: Program -> Boolean -> Aff { ends :: Set String, verdict :: String, text :: String, orders :: Int }
outcomes program skip = do
  ends <- liftEffect (Ref.new Set.empty)
  { verdict, text } <- explore { limit: 2000, samples: 0, seed: 1, skip } (check program \end -> Ref.modify_ (Set.insert end) ends)
  { ends: _, verdict, text, orders: fromMaybe 0 (Int.fromString (takeWhile (_ /= codePointFromChar ' ') text)) } <$> liftEffect (Ref.read ends)

type World =
  { refs :: Array (Ref Int)
  , vars :: Array (AVar Int)
  , fibers :: Ref (Array { fiber :: Fiber (Either Error Unit), own :: Ref String })
  -- What each `Watch` has seen.
  , watched :: Ref (Array (Ref (Array String)))
  , process :: Process
  }

check :: Program -> (String -> Effect Unit) -> EveryOrder
check { fibers, waits } note = everyOrder do
  world <- { refs: _, vars: _, fibers: _, watched: _, process: _ }
    <$> liftEffect (traverse Ref.new [ 1, 2 ])
    <*> sequence [ AVar.new 7, AVar.empty ]
    <*> liftEffect (Ref.new [])
    <*> liftEffect (Ref.new [])
    <*> newProcess "process"
  for_ fibers (fork world forkAff)
  if waits then untilQuiet else anyTime "step" *> anyTime "step"
  liftEffect do
    refs <- traverse (map show <<< Ref.read) world.refs
    said <- traverse (Ref.read <<< _.own) =<< Ref.read world.fibers
    watched <- traverse (map show <<< Ref.read) =<< Ref.read world.watched
    note (joinWith "; " (refs <> said <> sort watched))
  pure true

-- | Each fiber keeps what it has seen for itself.
fork :: World -> (Aff (Either Error Unit) -> Aff (Fiber (Either Error Unit))) -> Body -> Aff Unit
fork world how body = do
  own <- liftEffect (Ref.new "")
  fiber <- how (attempt (run world own body))
  liftEffect (Ref.modify_ (_ <> [ { fiber, own } ]) world.fibers)

run :: World -> Ref String -> Body -> Aff Unit
run world own = traverse_ case _ of
  Step -> step
  Change n -> onRef n (Ref.modify_ \x -> (x * 3 + n + 1) `mod` 1000)
  Set n -> onRef n (Ref.write (n + 5))
  See n -> onRef n (Ref.read >=> say)
  -- The values one after another, however long each of them stays.
  Watch -> do
    seen <- liftEffect (Ref.new [])
    liftEffect (Ref.modify_ (_ <> [ seen ]) world.watched)
    always "anything" do
      value <- joinWith "-" <$> traverse (map show <<< Ref.read) world.refs
      Ref.modify_ (\before -> if index before (length before - 1) == Just value then before else before <> [ value ]) seen
      pure true
  Now -> liftEffect do
    Milliseconds time <- unInstant <$> now
    say (time % 1000.0)
  Random -> liftEffect (Random.randomInt 0 9999 >>= say)
  Choose -> choose "which" [ "a", "b" ] >>= tell
  Quiet -> untilQuiet
  Delay n -> delay (Milliseconds (Int.toNumber (10 * (n + 1))))
  Put n -> onVar n (AVar.put n)
  Take n -> onVar n AVar.take >>= tell
  TryTake n -> onVar n AVar.tryTake >>= tell
  Peek n -> onVar n AVar.read >>= tell
  Join n -> onFiber n \fiber -> joinFiber fiber *> tell "joined"
  Kill n -> onFiber n \fiber -> killFiber (error "killed") fiber *> tell "killed"
  Crash -> crash world.process
  Both a b -> sequential ((\_ _ -> unit) <$> parallel (go a) <*> parallel (go b))
  Either a b -> sequential (parallel (go a) <|> parallel (go b))
  Guarded a -> bracket step (\_ -> step *> tell "over") (\_ -> go a)
  Ask a -> start world.process "asked" (go a)
  Fork a -> fork world forkAff a
  Suspend a -> fork world suspendAff a
  Supervise a -> supervise (fork world forkAff a *> step)
  where
  go body = run world own body
  step = anyTime "step"

  tell :: forall a. Show a => a -> Aff Unit
  tell = liftEffect <<< say

  say :: forall a. Show a => a -> Effect Unit
  say what = Ref.modify_ (_ <> show what <> " ") own
  onRef n use = liftEffect (for_ (index world.refs n) use)

  onVar :: forall a. Int -> (AVar Int -> Aff a) -> Aff a
  onVar n use = use (at world.vars n)
  onFiber n use = liftEffect (Ref.read world.fibers) >>= \all -> for_ (index all n) (use <<< _.fiber)
