-- | Programs that run in several processes, for an `EveryOrder`. A process can crash, the
-- | network can split between processes, and what is sent between two of them can get lost,
-- | duplicated, or come late.
module Proof.Network (Process, crash, later, newProcess, newResourceId, onCrash, outside, partition, request, requestUnreliably, resumeHere, start) where

import Prelude

import Data.Either (Either(..))
import Effect (Effect)
import Effect.Aff (Aff, effectCanceler, launchAff_, makeAff, runAff_)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime, choose)

-- | Something that can crash by itself, such as a server or a browser tab.
foreign import data Process :: Type

newProcess :: String -> Aff Process
newProcess name = liftEffect (newProcessImpl name)

-- | At some point, everything in the process stops, wherever it is. Nothing is cleaned up,
-- | also not by `bracket`. It counts as running again right away, so to say what it does
-- | then, `start` that after this.
crash :: Process -> Aff Unit
crash process = anyTime (nameOf process <> " crashes") *> liftEffect (crashImpl process)

-- | At some point, the network splits between two processes so requests between them
-- | cannot be delivered or answered. Returns an effect that heals the partition.
partition :: Process -> Process -> Aff (Effect Unit)
partition a b = anyTime (nameOf a <> " and " <> nameOf b <> " partition") *> liftEffect (partitionImpl a b)

-- | Runs something in a process, without waiting for it. The name is for showing an order.
start :: Process -> String -> Aff Unit -> Aff Unit
start process task program = liftEffect (inside process task (launchAff_ program))

-- | Runs something in another process, and waits for what comes out. It fails if no answer
-- | comes, which can happen at any time. The other process doesn't notice: it may be done,
-- | on its way, or only get the request later.
request :: forall a. Process -> String -> Aff a -> Aff a
request process task handler = sendRequest process task 1 handler

-- | Like `request`, except the network may drop the request or deliver it more than once
-- | (0, 1, or 2 times). Useful for checking that handlers are idempotent.
requestUnreliably :: forall a. Process -> String -> Aff a -> Aff a
requestUnreliably process task handler = do
  deliveries <- choose (task <> " deliveries") [ 1, 0, 2 ]
  sendRequest process task deliveries handler

sendRequest :: forall a. Process -> String -> Int -> Aff a -> Aff a
sendRequest process task deliveries handler = makeAff \done -> do
  waiting <- Ref.new true
  answered <- Ref.new (pure unit)
  isBlocked <- linkTo process
  resume <- resumeHere
  let close = Ref.write false waiting *> join (Ref.read answered) *> Ref.write (pure unit) answered
  forget <- later (task <> " gets no answer") (close *> done (Left (error ("no answer to " <> task))))
  let
    deliver label = inside process task do
      (anyTime label *> liftEffect isBlocked) # runAff_ case _ of
        Right false -> handler # runAff_ \answer ->
          whenM (Ref.read waiting) $ resume do
            cancel <- later (task <> " gets an answer") do
              unlessM isBlocked do
                whenM (Ref.read waiting) (close *> forget *> done answer)
            Ref.modify_ (_ *> cancel) answered
        _ -> pure unit
  when (deliveries >= 1) (deliver "gets the request")
  when (deliveries >= 2) (deliver "gets a duplicate request")
  pure (effectCanceler (close *> forget))

-- | Runs an effect outside of any process, such as for a database or message broker
-- | created inside a helper.
foreign import outside :: Effect Unit -> Effect Unit

-- | For what lives outside of a process, such as a database, and calls it back from
-- | somewhere else. Runs such a call as part of what asked for it.
foreign import resumeHere :: Effect (Effect Unit -> Effect Unit)

-- | What happens on the outside when the process that runs this crashes, such as closing its
-- | connection. The result takes that back.
foreign import onCrash :: Effect Unit -> Effect (Effect Unit)

-- | Unique within one explored execution, for opaque resource handles.
foreign import newResourceId :: Effect Int

foreign import newProcessImpl :: String -> Effect Process
foreign import nameOf :: Process -> String
-- | Does something at any time, like `anyTime`. The result takes it back.
foreign import later :: String -> Effect Unit -> Effect (Effect Unit)
foreign import inside :: Process -> String -> Effect Unit -> Effect Unit
foreign import crashImpl :: Process -> Effect Unit
foreign import partitionImpl :: Process -> Process -> Effect (Effect Unit)
foreign import linkTo :: Process -> Effect (Effect Boolean)
