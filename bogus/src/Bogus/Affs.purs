module Bogus.Affs where

import Prelude

import Control.Monad.Error.Class (catchError, throwError, try)
import Data.Either (Either(..))
import Effect (Effect, forE)
import Effect.Aff (Aff, Milliseconds(..), delay, forkAff, joinFiber)
import Effect.Class (liftEffect)
import Effect.Console (log)
import Effect.Exception (Error, catchException, error, throwException)
import Proof (Theorem, qed, theorem, (===))

orderIgnored :: Theorem
orderIgnored = theorem ((delay (Milliseconds 1.0) *> liftEffect (log "a")) === (liftEffect (log "a") *> delay (Milliseconds 1.0))) qed

delayIgnored :: Theorem
delayIgnored = theorem (delay (Milliseconds 1.0) === (pure unit :: Aff Unit)) qed

neverFails :: forall a. Aff a -> Theorem
neverFails action = theorem (try action === (Right <$> action)) qed

effectsUndone :: Error -> Theorem
effectsUndone e = theorem (catchError (liftEffect (log "a") *> throwError e) (\_ -> pure unit) === (pure unit :: Aff Unit)) qed

-- | JavaScript can throw things that aren't errors.
rethrown :: forall a. Effect a -> Theorem
rethrown action = theorem (catchException throwException action === action) qed

forkIsCall :: forall a. Aff a -> Theorem
forkIsCall action = theorem ((forkAff action >>= joinFiber) === action) qed

endlessly :: Aff Unit -> Aff Unit
endlessly action = action *> endlessly action

endlessIsNothing :: Aff Unit -> Theorem
endlessIsNothing action = theorem (endlessly action === pure unit) qed

endlessIsCaught :: Aff Unit -> Theorem
endlessIsCaught action = theorem (catchError (endlessly action) (\_ -> pure unit) === pure unit) qed
