-- | An at-least-once message queue for an `EveryOrder`. Messages are leased to consumers with
-- | a visibility timeout (either `AnyTime` or a virtual timer), automatically redelivered if a
-- | consumer crashes or its lease expires, and moved to a dead-letter queue after `maxAttempts`.
module Proof.Queue
  ( Delivery
  , Lease
  , Queue
  , VisibilityTimeout(..)
  , ack
  , deadLetters
  , enqueue
  , inFlight
  , nack
  , newQueue
  , newQueueWith
  , pending
  , receive
  , tryReceive
  ) where

import Prelude

import Data.Array (length, snoc, uncons)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Effect.Aff (Aff, error, throwError)
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime)
import Proof.Network (newResourceId, onCrash)
import Proof.Network.Line (Line, newLine, waitInLine, wakeNext)
import Proof.Queue.Expiry (expiresAfter, expiresAnyTime)

-- | How a leased message's visibility timeout behaves.
data VisibilityTimeout
  = NoTimeout
  | AnyTime
  | AfterMs Int

derive instance Eq VisibilityTimeout

instance Show VisibilityTimeout where
  show = case _ of
    NoTimeout -> "NoTimeout"
    AnyTime -> "AnyTime"
    AfterMs ms -> "(AfterMs " <> show ms <> ")"

-- | Opaque receipt identifying a specific delivery attempt of a message.
newtype Lease = Lease { owner :: Int, id :: Int, token :: Int }

derive instance Eq Lease
derive instance Ord Lease

-- | A leased message returned by `receive` or `tryReceive`.
type Delivery a =
  { id :: Int
  , attempt :: Int
  , payload :: a
  , lease :: Lease
  }

type Message a =
  { id :: Int
  , payload :: a
  , attempts :: Int
  }

type ActiveLease a =
  { msg :: Message a
  , token :: Int
  , cancel :: Effect Unit
  }

newtype Queue a = Queue
  { owner :: Int
  , maxAttempts :: Int
  , visibilityTimeout :: VisibilityTimeout
  , ids :: Ref Int
  , tokens :: Ref Int
  , ready :: Ref (Array (Message a))
  , inFlight :: Ref (Map Int (ActiveLease a))
  , dead :: Ref (Array a)
  -- Those that `receive` when nothing is ready.
  , line :: Line
  }

-- | Creates a queue with sensible defaults (`maxAttempts: 3`, `visibilityTimeout: AnyTime`).
-- | Visibility timeouts always run outside any `Process` so they outlive crashing workers.
newQueue :: forall a. Aff (Queue a)
newQueue = newQueueWith { maxAttempts: 3, visibilityTimeout: AnyTime }

-- | Creates a queue with the given delivery limit and visibility timeout mode.
newQueueWith :: forall a. { maxAttempts :: Int, visibilityTimeout :: VisibilityTimeout } -> Aff (Queue a)
newQueueWith { maxAttempts, visibilityTimeout } = do
  when (maxAttempts <= 0) (throwError (error "maxAttempts must be positive"))
  case visibilityTimeout of
    AfterMs ms | ms < 0 -> throwError (error "visibilityTimeout must be non-negative")
    _ -> pure unit
  liftEffect $ map Queue $
    { owner: _, maxAttempts, visibilityTimeout, ids: _, tokens: _, ready: _, inFlight: _, dead: _, line: _ }
      <$> newResourceId
      <*> Ref.new 0
      <*> Ref.new 0
      <*> Ref.new []
      <*> Ref.new Map.empty
      <*> Ref.new []
      <*> newLine

-- | Enqueues a new message at the back of the queue.
enqueue :: forall a. Queue a -> a -> Aff Unit
enqueue (Queue state) payload = do
  anyTime "enqueue"
  liftEffect do
    id <- Ref.modify (_ + 1) state.ids
    Ref.modify_ (_ `snoc` { id, payload, attempts: 0 }) state.ready
    void (wakeNext state.line)

-- | Waits until a message is ready, then leases it to the calling consumer.
-- | If the consumer's process crashes or the visibility timeout fires before `ack`, the message
-- | is returned to the queue (or moved to `deadLetters` once `maxAttempts` is reached).
receive :: forall a. Queue a -> Aff (Delivery a)
receive q@(Queue state) = do
  anyTime "receive"
  go
  where
  go = liftEffect (popReady state) >>= case _ of
    Just msg -> liftEffect (leaseMessage q msg)
    Nothing -> waitInLine state.line (void (wakeNext state.line)) *> go

-- | Leases the next ready message immediately if one is available, or returns `Nothing`.
tryReceive :: forall a. Queue a -> Aff (Maybe (Delivery a))
tryReceive q@(Queue state) = do
  anyTime "tryReceive"
  liftEffect $ popReady state >>= case _ of
    Nothing -> pure Nothing
    Just msg -> Just <$> leaseMessage q msg

-- | Acknowledges a delivery, permanently removing it from the queue.
-- | Returns `true` if the lease was still active, or `false` if it had already expired or been settled.
ack :: forall a. Queue a -> Delivery a -> Aff Boolean
ack (Queue state) { lease: Lease { owner, id, token } } = do
  anyTime "ack"
  liftEffect do
    active <- Ref.read state.inFlight
    case Map.lookup id active of
      Just entry | owner == state.owner && entry.token == token -> do
        Ref.write (Map.delete id active) state.inFlight
        entry.cancel
        pure true
      _ -> pure false

-- | Negatively acknowledges a delivery, releasing the message for immediate redelivery
-- | (or moving it to `deadLetters` if this was its final attempt).
-- | Returns `true` if the lease was still active, or `false` if it had already expired or been settled.
nack :: forall a. Queue a -> Delivery a -> Aff Boolean
nack q@(Queue state) { lease: Lease { owner, id, token } } = do
  anyTime "nack"
  liftEffect do
    active <- Ref.read state.inFlight
    case Map.lookup id active of
      Just entry | owner == state.owner && entry.token == token -> do
        releaseLease q id token
        pure true
      _ -> pure false

-- | Messages that exceeded `maxAttempts` without being acknowledged.
deadLetters :: forall a. Queue a -> Effect (Array a)
deadLetters (Queue state) = Ref.read state.dead

-- | Number of messages currently queued or in-flight (neither acknowledged nor dead-lettered).
pending :: forall a. Queue a -> Effect Int
pending (Queue state) = (+) <$> (length <$> Ref.read state.ready) <*> (Map.size <$> Ref.read state.inFlight)

-- | Number of messages currently leased to consumers.
inFlight :: forall a. Queue a -> Effect Int
inFlight (Queue state) = Map.size <$> Ref.read state.inFlight

popReady :: forall a r. { ready :: Ref (Array (Message a)) | r } -> Effect (Maybe (Message a))
popReady state = Ref.read state.ready >>= uncons >>> case _ of
  Nothing -> pure Nothing
  Just { head, tail } -> Just head <$ Ref.write tail state.ready

leaseMessage :: forall a. Queue a -> Message a -> Effect (Delivery a)
leaseMessage q@(Queue state) msg = do
  let attempt = msg.attempts + 1
  let updated = msg { attempts = attempt }
  token <- Ref.modify (_ + 1) state.tokens
  forgetCrash <- onCrash (releaseLease q msg.id token)
  let expire = releaseLease q msg.id token
  cancelTimer <- case state.visibilityTimeout of
    NoTimeout -> pure (pure unit)
    AnyTime -> expiresAnyTime "lease expires" expire
    AfterMs ms -> expiresAfter ms expire
  let cancel = forgetCrash *> cancelTimer
  Ref.modify_ (Map.insert msg.id { msg: updated, token, cancel }) state.inFlight
  pure { id: msg.id, attempt, payload: msg.payload, lease: Lease { owner: state.owner, id: msg.id, token } }

releaseLease :: forall a. Queue a -> Int -> Int -> Effect Unit
releaseLease (Queue state) id token = do
  active <- Ref.read state.inFlight
  case Map.lookup id active of
    Just entry | entry.token == token -> do
      Ref.write (Map.delete id active) state.inFlight
      entry.cancel
      if entry.msg.attempts >= state.maxAttempts then
        Ref.modify_ (_ `snoc` entry.msg.payload) state.dead
      else do
        Ref.modify_ (_ `snoc` entry.msg) state.ready
        void (wakeNext state.line)
    _ -> pure unit
