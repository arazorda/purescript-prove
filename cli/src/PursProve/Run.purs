module PursProve.Run (Command, Result, packageRoot, run, runAll) where

import Prelude

import Effect (Effect)
import Effect.Uncurried (EffectFn1, EffectFn2, mkEffectFn1, runEffectFn2)

type Result = { status :: Int, stdout :: String, stderr :: String }

-- | Runs a program to its end. The status is 127 when the program doesn't exist.
run :: String -> Array String -> Effect Result
run = runEffectFn2 runImpl

foreign import runImpl :: EffectFn2 String (Array String) Result

type Command = { program :: String, args :: Array String }

-- | Runs programs at the same time, and goes on when all of them have ended.
runAll :: Array Command -> (Array Result -> Effect Unit) -> Effect Unit
runAll commands done = runEffectFn2 runAllImpl commands (mkEffectFn1 done)

foreign import runAllImpl :: EffectFn2 (Array Command) (EffectFn1 (Array Result) Unit) Unit

-- | The folder of the nearest `lean-toolchain` file above the running script.
foreign import packageRoot :: Effect String
