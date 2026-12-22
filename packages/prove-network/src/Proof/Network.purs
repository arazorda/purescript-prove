-- | Programs that run in several processes, for an `EveryOrder`. A process can crash, and
-- | what is sent between two of them can get lost or come late.
module Proof.Network (Process, crash, later, newProcess, onCrash, request, resumeHere, start) where

import Prelude

import Data.Either (Either(..))
import Effect (Effect)
import Effect.Aff (Aff, effectCanceler, launchAff_, makeAff, runAff_)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime)

-- | Something that can crash by itself, such as a server or a browser tab.
foreign import data Process :: Type

newProcess :: String -> Aff Process
newProcess name = liftEffect (newProcessImpl name)

-- | At some point, everything in the process stops, wherever it is. Nothing is cleaned up,
-- | also not by `bracket`. It counts as running again right away, so to say what it does
-- | then, `start` that after this.
crash :: Process -> Aff Unit
crash process = anyTime (nameOf process <> " crashes") *> liftEffect (crashImpl process)

-- | Runs something in a process, without waiting for it. The name is for showing an order.
start :: Process -> String -> Aff Unit -> Aff Unit
start process task program = liftEffect (inside process task (launchAff_ program))

-- | Runs something in another process, and waits for what comes out. It fails if no answer
-- | comes, which can happen at any time. The other process doesn't notice: it may be done,
-- | on its way, or only get the request later.
request :: forall a. Process -> String -> Aff a -> Aff a
request process task handler = makeAff \done -> do
  waiting <- Ref.new true
  answered <- Ref.new (pure unit)
  resume <- resumeHere
  let close = Ref.write false waiting *> join (Ref.read answered)
  forget <- later (task <> " gets no answer") (close *> done (Left (error ("no answer to " <> task))))
  inside process task do
    anyTime "gets the request" *> handler # runAff_ \answer ->
      whenM (Ref.read waiting) $ resume do
        later (task <> " gets an answer") (forget *> done answer) >>= flip Ref.write answered
  pure (effectCanceler (close *> forget))

-- | For what lives outside of a process, such as a database, and calls it back from
-- | somewhere else. Runs such a call as part of what asked for it.
foreign import resumeHere :: Effect (Effect Unit -> Effect Unit)

-- | What happens on the outside when the process that runs this crashes, such as closing its
-- | connection. The result takes that back.
foreign import onCrash :: Effect Unit -> Effect (Effect Unit)

foreign import newProcessImpl :: String -> Effect Process
foreign import nameOf :: Process -> String
-- | Does something at any time, like `anyTime`. The result takes it back.
foreign import later :: String -> Effect Unit -> Effect (Effect Unit)
foreign import inside :: Process -> String -> Effect Unit -> Effect Unit
foreign import crashImpl :: Process -> Effect Unit
