-- | The laws that proofs use for `Aff` and exceptions, on the real ones.
module Edges.Affs.Checks where

import Prelude

import Control.Monad.Error.Class (catchError, throwError)
import Data.Array (all)
import Data.Bifunctor (lmap)
import Data.Either (Either)
import Data.Traversable (sequence)
import Effect.Aff (Aff, attempt)
import Effect.Class (liftEffect)
import Effect.Exception (catchException, error, message, throwException)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, anyTime, choose, everyOrder)
import Proof.Machine (EveryState, canReach, everyState, values)

type Kind = { waits :: Boolean, throws :: Boolean }

type Log = Ref (Array String)

action :: String -> Kind -> Log -> String -> Aff String
action name kind log input = do
  when kind.waits (anyTime name)
  liftEffect (Ref.modify_ (_ <> [ output ]) log)
  if kind.throws then throwError (error output) else pure output
  where
  output = name <> "(" <> input <> ")"

-- | What it logs and how it ends.
observed :: (Log -> Aff String) -> Aff { log :: Array String, ending :: Either String String }
observed program = do
  ref <- liftEffect (Ref.new [])
  result <- attempt (program ref)
  log <- liftEffect (Ref.read ref)
  pure { log, ending: lmap message result }

same :: (Log -> Aff String) -> (Log -> Aff String) -> Aff Boolean
same a b = (==) <$> observed a <*> observed b

laws :: EveryOrder
laws = everyOrder do
  m <- action "m" <$> choose "m" values
  f <- action "f" <$> choose "f" values
  g <- action "g" <$> choose "g" values
  let
    m' log = m log ""
    caught k log e = k log (message e)
  all identity <$> sequence
    [ same (\l -> (m' l >>= f l) >>= g l) (\l -> m' l >>= \a -> f l a >>= g l)
    , same (\l -> throwError (error "e") >>= f l) (\_ -> throwError (error "e"))
    , same (\l -> catchError (pure "a") (caught f l)) (\_ -> pure "a")
    , same (\l -> catchError (throwError (error "e")) (caught f l)) (\l -> f l "e")
    , same (\l -> catchError (m' l) throwError) m'
    , same (\l -> catchError (catchError (m' l) (caught f l)) (caught g l)) (\l -> catchError (m' l) (\e -> catchError (caught f l e) (caught g l)))
    , same (\_ -> liftEffect (throwException (error "e"))) (\_ -> throwError (error "e"))
    , same (\_ -> liftEffect (catchException (pure <<< message) (throwException (error "e")))) (\_ -> pure "e")
    ]

-- | A machine next to `laws` loads other JavaScript, for which `laws` mustn't try more orders.
machine :: EveryState
machine = everyState { start: [ false ], actions: [ unit ], step: \_ _ -> true } [ canReach "the end" identity ]
