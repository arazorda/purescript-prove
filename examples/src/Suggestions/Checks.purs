module Suggestions.Checks where

import Prelude

import Control.Alt ((<|>))
import Control.Parallel (parallel, sequential)
import Data.Maybe (Maybe(..))
import Data.Traversable (traverse, traverse_)
import Effect.Aff (Aff, Milliseconds(..), delay, forkAff, joinFiber)
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, anyTime, everyOrder)
import Suggestions (newBox, search)

server :: String -> Aff String
server text = anyTime ("the answer to " <> show text) $> ("results for " <> text)

latestAnswerIsShown :: EveryOrder
latestAnswerIsShown = everyOrder do
  box <- newBox
  typed <- traverse (forkAff <<< search server box) [ "p", "pu", "pur" ]
  traverse_ joinFiber typed
  shown <- liftEffect (Ref.read box.shown)
  pure (shown == "results for pur")

withTimeout :: forall a. Milliseconds -> Aff a -> Aff (Maybe a)
withTimeout time action = sequential (parallel (Just <$> action) <|> parallel (Nothing <$ delay time))

-- | A timer that starts at the same time and is shorter always wins.
shorterTimerWins :: EveryOrder
shorterTimerWins = everyOrder do
  result <- withTimeout (Milliseconds 100.0) (delay (Milliseconds 50.0) $> "done")
  pure (result == Just "done")
