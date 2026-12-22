-- | Other programs, and where this package is.
module PursProve.Run (Result, fail, packageRoot, run) where

import Prelude

import Data.Either (Either(..))
import Effect (Effect)
import Effect.Aff (Aff, Error, error, makeAff, throwError)
import Effect.Uncurried (EffectFn1, EffectFn4, mkEffectFn1, runEffectFn4)

type Result = { status :: Int, stdout :: String, stderr :: String }

-- | The folder of the nearest `lean-toolchain` file above the running script.
foreign import packageRoot :: Effect String

foreign import runImpl :: EffectFn4 String (Array String) (EffectFn1 Error Unit) (EffectFn1 Result Unit) Unit

-- | Runs a program to its end. Only so many run at once.
run :: String -> Array String -> Aff Result
run program args = makeAff \done -> mempty <$ runEffectFn4 runImpl program args (mkEffectFn1 (done <<< Left)) (mkEffectFn1 (done <<< Right))

fail :: forall a. String -> Aff a
fail = throwError <<< error
