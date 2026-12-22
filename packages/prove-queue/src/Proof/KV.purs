-- | An atomic key-value store with versioned CAS (ETag), conditional inserts (`putIfAbsent`),
-- | and optional TTL expiry for an `EveryOrder`.
module Proof.KV
  ( Entry
  , Store
  , Ttl(..)
  , Version
  , compareAndDelete
  , compareAndSet
  , compareAndSetWithTtl
  , delete
  , entries
  , get
  , newStore
  , put
  , putIfAbsent
  , putIfAbsentWithTtl
  , putWithTtl
  , snapshot
  ) where

import Prelude

import Data.Int (toNumber)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Time.Duration (Milliseconds(..))
import Effect (Effect)
import Effect.Aff (Aff, delay, error, killFiber, launchAff_, runAff, throwError)
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (anyTime)
import Proof.Network (later, resumeHere)

-- | Monotonic version / ETag for optimistic concurrency control.
newtype Version = Version Int

derive instance Eq Version
derive instance Ord Version

instance Show Version where
  show (Version n) = "(Version " <> show n <> ")"

-- | A value along with its current version.
type Entry v =
  { value :: v
  , version :: Version
  }

-- | How a key's TTL expires.
data Ttl
  = AnyTime
  | AfterMs Int

derive instance Eq Ttl

instance Show Ttl where
  show = case _ of
    AnyTime -> "AnyTime"
    AfterMs ms -> "(AfterMs " <> show ms <> ")"

type Stored v =
  { value :: v
  , version :: Version
  , cancelTtl :: Effect Unit
  }

newtype Store k v = Store
  { versions :: Ref Int
  , data :: Ref (Map k (Stored v))
  , outside :: Effect Unit -> Effect Unit
  }

-- | Creates a new empty key-value store. Make it outside of any `Process` (at the top of an
-- | `EveryOrder`) so TTL expiry outlives crashing workers.
newStore :: forall k v. Aff (Store k v)
newStore = liftEffect $ map Store $ { versions: _, data: _, outside: _ }
  <$> Ref.new 0
  <*> Ref.new Map.empty
  <*> resumeHere

-- | Reads the current value and version for a key, if present.
get :: forall k v. Ord k => Store k v -> k -> Aff (Maybe (Entry v))
get (Store s) k = do
  anyTime "kv get"
  liftEffect $ map toEntry <<< Map.lookup k <$> Ref.read s.data

-- | Unconditionally sets a key with no TTL, returning its new version.
put :: forall k v. Ord k => Store k v -> k -> v -> Aff Version
put store k v = do
  anyTime "kv put"
  liftEffect (writeEntry store k v Nothing)

-- | Unconditionally sets a key with a TTL, returning its new version.
putWithTtl :: forall k v. Ord k => Store k v -> k -> v -> Ttl -> Aff Version
putWithTtl store k v ttl = do
  validateTtl ttl
  anyTime "kv put with ttl"
  liftEffect (writeEntry store k v (Just ttl))

-- | Atomically inserts a key only if it is currently absent (like Redis `SET NX` or S3
-- | `If-None-Match: *`). Returns `Just version` if inserted, `Nothing` if already present.
putIfAbsent :: forall k v. Ord k => Store k v -> k -> v -> Aff (Maybe Version)
putIfAbsent store@(Store s) k v = do
  anyTime "kv put if absent"
  liftEffect do
    current <- Ref.read s.data
    if Map.member k current then pure Nothing
    else Just <$> writeEntry store k v Nothing

-- | Atomically inserts a key with a TTL only if it is currently absent (like Redis `SET NX PX`).
putIfAbsentWithTtl :: forall k v. Ord k => Store k v -> k -> v -> Ttl -> Aff (Maybe Version)
putIfAbsentWithTtl store@(Store s) k v ttl = do
  validateTtl ttl
  anyTime "kv put if absent with ttl"
  liftEffect do
    current <- Ref.read s.data
    if Map.member k current then pure Nothing
    else Just <$> writeEntry store k v (Just ttl)

-- | Atomically updates a key only if it exists and has the expected `Version` (CAS / ETag).
-- | Returns `Just newVersion` on success, `Nothing` on version mismatch or missing key.
compareAndSet :: forall k v. Ord k => Store k v -> k -> Version -> v -> Aff (Maybe Version)
compareAndSet store@(Store s) k expected v = do
  anyTime "kv compare and set"
  liftEffect do
    current <- Ref.read s.data
    case Map.lookup k current of
      Just entry | entry.version == expected -> Just <$> writeEntry store k v Nothing
      _ -> pure Nothing

-- | Like `compareAndSet`, setting a new TTL on the updated entry.
compareAndSetWithTtl :: forall k v. Ord k => Store k v -> k -> Version -> v -> Ttl -> Aff (Maybe Version)
compareAndSetWithTtl store@(Store s) k expected v ttl = do
  validateTtl ttl
  anyTime "kv compare and set with ttl"
  liftEffect do
    current <- Ref.read s.data
    case Map.lookup k current of
      Just entry | entry.version == expected -> Just <$> writeEntry store k v (Just ttl)
      _ -> pure Nothing

-- | Deletes a key if present. Returns `true` if a key was removed.
delete :: forall k v. Ord k => Store k v -> k -> Aff Boolean
delete (Store s) k = do
  anyTime "kv delete"
  liftEffect do
    current <- Ref.read s.data
    case Map.lookup k current of
      Nothing -> pure false
      Just entry -> do
        Ref.write (Map.delete k current) s.data
        entry.cancelTtl
        pure true

-- | Atomically deletes a key only if it exists and has the expected `Version`.
compareAndDelete :: forall k v. Ord k => Store k v -> k -> Version -> Aff Boolean
compareAndDelete (Store s) k expected = do
  anyTime "kv compare and delete"
  liftEffect do
    current <- Ref.read s.data
    case Map.lookup k current of
      Just entry | entry.version == expected -> do
        Ref.write (Map.delete k current) s.data
        entry.cancelTtl
        pure true
      _ -> pure false

-- | Current values in the store (for assertions and `always` invariants).
snapshot :: forall k v. Store k v -> Effect (Map k v)
snapshot (Store s) = map _.value <$> Ref.read s.data

-- | Current entries with versions in the store.
entries :: forall k v. Store k v -> Effect (Map k (Entry v))
entries (Store s) = map toEntry <$> Ref.read s.data

toEntry :: forall v. Stored v -> Entry v
toEntry { value, version } = { value, version }

validateTtl :: Ttl -> Aff Unit
validateTtl = case _ of
  AfterMs ms | ms < 0 -> throwError (error "TTL must be non-negative")
  _ -> pure unit

writeEntry :: forall k v. Ord k => Store k v -> k -> v -> Maybe Ttl -> Effect Version
writeEntry store@(Store s) k v ttl = do
  current <- Ref.read s.data
  case Map.lookup k current of
    Nothing -> pure unit
    Just old -> old.cancelTtl
  version <- Version <$> Ref.modify (_ + 1) s.versions
  cancelTtl <- case ttl of
    Nothing -> pure (pure unit)
    Just mode -> startTtl s.outside mode (expireKey store k version)
  Ref.modify_ (Map.insert k { value: v, version, cancelTtl }) s.data
  pure version

expireKey :: forall k v. Ord k => Store k v -> k -> Version -> Effect Unit
expireKey (Store s) k version = do
  current <- Ref.read s.data
  case Map.lookup k current of
    Just entry | entry.version == version -> do
      Ref.write (Map.delete k current) s.data
      entry.cancelTtl
    _ -> pure unit

startTtl :: (Effect Unit -> Effect Unit) -> Ttl -> Effect Unit -> Effect (Effect Unit)
startTtl outside mode onExpire = case mode of
  AnyTime -> do
    cancelRef <- Ref.new (pure unit)
    outside do
      cancel <- later "ttl expires" onExpire
      Ref.write cancel cancelRef
    pure (join (Ref.read cancelRef))
  AfterMs ms -> scheduleAfter outside ms onExpire

scheduleAfter :: (Effect Unit -> Effect Unit) -> Int -> Effect Unit -> Effect (Effect Unit)
scheduleAfter outside ms action = do
  fiberRef <- Ref.new Nothing
  cancelled <- Ref.new false
  outside do
    fiber <- runAff (\_ -> pure unit) do
      delay (Milliseconds (toNumber ms))
      liftEffect (unlessM (Ref.read cancelled) action)
    Ref.write (Just fiber) fiberRef
  pure do
    Ref.write true cancelled
    Ref.read fiberRef >>= case _ of
      Nothing -> pure unit
      Just fiber -> do
        Ref.write Nothing fiberRef
        outside (launchAff_ (killFiber (error "cancelled") fiber))
