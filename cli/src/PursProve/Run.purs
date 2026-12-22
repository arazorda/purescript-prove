-- | Other programs, and where to find our own files.
module PursProve.Run (Result, cliFolder, fail, isInside, joinPath, run) where

import Prelude

import Data.Either (Either(..))
import Effect (Effect)
import Effect.Aff (Aff, Error, effectCanceler, error, makeAff, throwError)
import Effect.Uncurried (EffectFn1, EffectFn4, mkEffectFn1, runEffectFn4)

type Result = { status :: Int, stdout :: String, stderr :: String }

foreign import cliFolder :: String

foreign import joinPath :: Array String -> String

foreign import isInside :: String -> String -> Boolean

foreign import runImpl :: EffectFn4 String (Array String) (EffectFn1 Error Unit) (EffectFn1 Result Unit) (Effect Unit)

-- | Runs a program to its end. Only so many run at once.
run :: String -> Array String -> Aff Result
run program args = makeAff \done ->
  effectCanceler <$> runEffectFn4 runImpl program args (mkEffectFn1 (done <<< Left)) (mkEffectFn1 (done <<< Right))

fail :: forall a. String -> Aff a
fail = throwError <<< error
