module Retries.Proofs where

import Prelude

import Control.Monad.Error.Class (catchError, throwError, try)
import Data.Either (Either(..))
import Effect (Effect)
import Effect.Aff (Aff, Milliseconds(..), delay)
import Effect.Class (liftEffect)
import Effect.Console (log)
import Effect.Exception (Error, error)
import Effect.Exception as Exception
import Proof (Theorem, implies, holds, qed, theorem, (===))
import Retries (logged, ping, poll, positive, retry, successes, withDefault)

oneRetry :: forall a. Aff a -> Theorem
oneRetry action = theorem
  (retry 1 action === catchError action \_ -> delay (Milliseconds 100.0) *> action)
  qed

defaultNeverFails :: forall a. a -> Aff a -> Theorem
defaultNeverFails value action = theorem (try (withDefault value action) === (Right <$> withDefault value action)) qed

logsTheEnd :: Error -> Theorem
logsTheEnd e = theorem
  ( logged "job" (throwError e :: Aff Unit) === do
      liftEffect (log "start job")
      liftEffect (log "end job")
      throwError e
  )
  qed

positiveOrOne :: Int -> Theorem
positiveOrOne n = theorem (holds (n <= 0) `implies` (withDefault 1 (positive n) === pure 1)) qed

liftsTogether :: forall a b. Effect a -> (a -> Effect b) -> Theorem
liftsTogether m f = theorem (liftEffect (m >>= f) === ((liftEffect m :: Aff a) >>= \a -> liftEffect (f a))) qed

thrownIsCaught :: String -> Theorem
thrownIsCaught s = theorem (Exception.try (Exception.throw s :: Effect Int) === pure (Left (error s))) qed

pollRepeats :: Aff Unit -> Theorem
pollRepeats action = theorem (poll action === (action *> delay (Milliseconds 1000.0) *> poll action)) qed

pingUnfolds :: Aff Unit -> Theorem
pingUnfolds action = theorem (ping action === (action *> delay (Milliseconds 1000.0) *> ping action)) qed

failsAtOnce :: Error -> Theorem
failsAtOnce e = theorem (successes (throwError e) === pure 0) qed
