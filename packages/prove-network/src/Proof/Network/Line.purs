-- | A line to wait in, for what lives outside of a process and can't serve everybody at once,
-- | such as a queue or a pool of connections.
module Proof.Network.Line (Line, newLine, waitInLine, wakeNext) where

import Prelude

import Data.Array (filter, snoc, uncons)
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Effect.Aff (Aff, effectCanceler, makeAff)
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Network (onCrash, resumeHere)

newtype Line = Line { ids :: Ref Int, waiting :: Ref (Array { id :: Int, go :: Effect Unit }) }

newLine :: Effect Line
newLine = map Line $ { ids: _, waiting: _ } <$> Ref.new 0 <*> Ref.new []

-- | Waits for its turn. If it gets that, but is cancelled or crashes before it can go on, the
-- | turn would be lost. `passOn` runs then, and has to give it to somebody else.
waitInLine :: Line -> Effect Unit -> Aff Unit
waitInLine (Line { ids, waiting }) passOn = join $ makeAff \done -> do
  id <- Ref.modify (_ + 1) ids
  isCalled <- Ref.new false
  resume <- resumeHere
  let
    leave = Ref.read isCalled >>= if _ then passOn else Ref.modify_ (filter (\w -> w.id /= id)) waiting
  forget <- onCrash leave
  Ref.modify_ (_ `snoc` { id, go: Ref.write true isCalled *> resume (done (Right (liftEffect forget))) }) waiting
  pure (effectCanceler (forget *> leave))

-- | Gives the first one its turn, and says whether there was one.
wakeNext :: Line -> Effect Boolean
wakeNext (Line { waiting }) = Ref.read waiting >>= uncons >>> case _ of
  Nothing -> pure false
  Just { head, tail } -> true <$ (Ref.write tail waiting *> head.go)
