-- | Code in `Aff`: retries, clean-up and loops.
module Retries where

import Prelude

import Control.Monad.Error.Class (catchError, throwError, try)
import Control.Monad.Rec.Class (Step(..), tailRecM)
import Data.Either (Either(..))
import Effect.Aff (Aff, Milliseconds(..), delay)
import Effect.Class (liftEffect)
import Effect.Console (log)
import Effect.Exception (Error, error, message)

-- | Tries again after each failure, this many times at most.
retry :: forall a. Int -> Aff a -> Aff a
retry times action =
  if times <= 0 then action
  else catchError action \_ -> do
    delay (Milliseconds 100.0)
    retry (times - 1) action

withDefault :: forall a. a -> Aff a -> Aff a
withDefault value action = catchError action (\_ -> pure value)

logged :: forall a. String -> Aff a -> Aff a
logged name action = do
  liftEffect (log ("start " <> name))
  result <- try action
  liftEffect (log ("end " <> name))
  case result of
    Left e -> throwError e
    Right a -> pure a

positive :: Int -> Aff Int
positive n
  | n > 0 = pure n
  | otherwise = throwError (error "not positive")

-- | How many times the action succeeds before it fails.
successes :: Aff Unit -> Aff Int
successes action = tailRecM step 0
  where
  step n = try action <#> case _ of
    Left _ -> Done n
    Right _ -> Loop (n + 1)

-- | Runs until the action fails.
poll :: Aff Unit -> Aff Unit
poll action = do
  action
  delay (Milliseconds 1000.0)
  poll action

countDown :: Int -> Aff Unit
countDown n = when (n > 0) do
  liftEffect (log (show n))
  countDown (n - 1)

explain :: Either Error Int -> String
explain = case _ of
  Left e -> message e
  Right n -> show n
