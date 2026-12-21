-- | The laws that proofs use for `Aff` and exceptions, on the real ones.
module Edges.Affs.Checks where

import Prelude

import Control.Monad.Error.Class (catchError, throwError)
import Data.Array (all)
import Data.Either (Either(..))
import Data.Traversable (sequence)
import Effect (Effect, forE, foreachE)
import Effect.Aff (Aff, attempt)
import Effect.Class (liftEffect)
import Effect.Exception (error, message, throwException)
import Effect.Exception as Exception
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, anyTime, choose, everyOrder)

data Kind = Returns | Throws | LogsAndReturns | LogsAndThrows | WaitsAndReturns | WaitsAndThrows

instance Show Kind where
  show = case _ of
    Returns -> "returns"
    Throws -> "throws"
    LogsAndReturns -> "logs and returns"
    LogsAndThrows -> "logs and throws"
    WaitsAndReturns -> "waits and returns"
    WaitsAndThrows -> "waits and throws"

type Log = Ref (Array String)

note :: Log -> String -> Effect Unit
note log line = Ref.modify_ (_ <> [ line ]) log

action :: String -> Kind -> Log -> String -> Aff String
action name kind log input = case kind of
  Returns -> pure output
  Throws -> throwError (error output)
  LogsAndReturns -> noted $> output
  LogsAndThrows -> noted *> throwError (error output)
  WaitsAndReturns -> anyTime name *> noted $> output
  WaitsAndThrows -> anyTime name *> noted *> throwError (error output)
  where
  output = name <> "(" <> input <> ")"
  noted = liftEffect (note log output)

-- | What it logs and how it ends.
observed :: (Log -> Aff String) -> Aff { log :: Array String, ending :: Either String String }
observed program = do
  log <- liftEffect (Ref.new [])
  result <- attempt (program log)
  lines <- liftEffect (Ref.read log)
  pure
    { log: lines
    , ending: case result of
        Left e -> Left (message e)
        Right a -> Right a
    }

same :: (Log -> Aff String) -> (Log -> Aff String) -> Aff Boolean
same a b = (==) <$> observed a <*> observed b

sequencing :: EveryOrder
sequencing = everyOrder do
  let kinds = [ Returns, Throws, LogsAndReturns, LogsAndThrows, WaitsAndReturns, WaitsAndThrows ]
  m <- action "m" <$> choose "m" kinds
  f <- action "f" <$> choose "f" kinds
  g <- action "g" <$> choose "g" kinds
  let
    m' log = m log ""
    caught k log e = k log (message e)
  all identity <$> sequence
    [ same (\l -> pure "a" >>= f l) (\l -> f l "a")
    , same (\l -> m' l >>= pure) m'
    , same (\l -> (m' l >>= f l) >>= g l) (\l -> m' l >>= \a -> f l a >>= g l)
    , same (\l -> throwError (error "e") >>= f l) (\_ -> throwError (error "e"))
    , same (\l -> catchError (pure "a") (caught f l)) (\_ -> pure "a")
    , same (\l -> catchError (throwError (error "e")) (caught f l)) (\l -> f l "e")
    , same (\l -> catchError (m' l) throwError) m'
    , same (\l -> catchError (catchError (m' l) (caught f l)) (caught g l)) (\l -> catchError (m' l) (\e -> catchError (caught f l e) (caught g l)))
    , same (\l -> m' l *> f l "a") (\l -> m' l >>= \_ -> f l "a")
    ]

data EffectKind = Gives | Fails

instance Show EffectKind where
  show = case _ of
    Gives -> "gives"
    Fails -> "fails"

lifting :: EveryOrder
lifting = everyOrder do
  let
    effect name kind log input = do
      note log (name <> input)
      case kind of
        Gives -> pure name
        Fails -> throwException (error name)
  m <- effect "m" <$> choose "m" [ Gives, Fails ]
  f <- effect "f" <$> choose "f" [ Gives, Fails ]
  all identity <$> sequence
    [ same (\l -> liftEffect (m l "" >>= f l)) (\l -> liftEffect (m l "") >>= \a -> liftEffect (f l a))
    , same (\_ -> liftEffect (throwException (error "e"))) (\_ -> throwError (error "e"))
    , same (\l -> liftEffect (Exception.catchException (\e -> f l (message e)) (m l ""))) (\l -> catchError (liftEffect (m l "")) (\e -> liftEffect (f l (message e))))
    , same (\l -> liftEffect (forE 3 6 (note l <<< show)) $> "") (\l -> liftEffect (note l "3" *> note l "4" *> note l "5") $> "")
    , same (\l -> liftEffect (foreachE [ "x", "y" ] (note l)) $> "") (\l -> liftEffect (note l "x" *> note l "y") $> "")
    ]
