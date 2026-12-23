-- | Other programs, and where to find our own files.
module PursProve.Run (Result, acquire, atomicWrite, cacheHit, compilation, configure, digest, newId, stats, cliFolder, fail, isInside, joinPath, run, runInput) where

import Prelude

import Data.Either (Either(..))
import Effect (Effect)
import Effect.Aff (Aff, Error, effectCanceler, error, makeAff, throwError)
import Effect.Uncurried (EffectFn1, EffectFn6, mkEffectFn1, runEffectFn6)

type Result = { status :: Int, stdout :: String, stderr :: String }

foreign import cliFolder :: String

foreign import joinPath :: Array String -> String

foreign import isInside :: String -> String -> Boolean

foreign import compilation :: String -> String -> Array { name :: String, path :: String } -> Effect { hit :: Boolean, save :: Effect Unit }
foreign import configure :: Int -> Effect Int
foreign import newId :: Effect String
foreign import acquire :: String -> Effect (Effect Unit)
foreign import atomicWrite :: String -> String -> Effect Unit
foreign import digest :: String -> String
foreign import cacheHit :: Effect Unit
foreign import stats :: Effect { ms :: Number, hits :: Int }

foreign import runImpl :: EffectFn6 Int String (Array String) String (EffectFn1 Error Unit) (EffectFn1 Result Unit) (Effect Unit)

-- | Runs a program to its end. Only so many run at once.
run :: String -> Array String -> Aff Result
run program args = runInput 1 program args ""

runInput :: Int -> String -> Array String -> String -> Aff Result
runInput slots program args input = makeAff \done ->
  effectCanceler <$> runEffectFn6 runImpl slots program args input (mkEffectFn1 (done <<< Left)) (mkEffectFn1 (done <<< Right))

fail :: forall a. String -> Aff a
fail = throwError <<< error
