module PursProve.Run (packageRoot, run) where

import Effect (Effect)
import Effect.Uncurried (EffectFn2, runEffectFn2)

type Result = { status :: Int, stdout :: String, stderr :: String }

-- | Runs a program to its end. The status is 127 when the program doesn't exist.
run :: String -> Array String -> Effect Result
run = runEffectFn2 runImpl

foreign import runImpl :: EffectFn2 String (Array String) Result

-- | The folder of the nearest `lean-toolchain` file above the running script.
foreign import packageRoot :: Effect String
