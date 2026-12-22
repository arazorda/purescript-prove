-- | Tests run in a process each, because some of them replace timers and the like.
module Test.Process (Result, exploring, exploringIn, models, plain) where

import Prelude

import Effect.Aff (Aff)
import PursProve.Run (run)

type Result = { status :: Int, stdout :: String, stderr :: String }

-- | Runs the `main` of a module.
plain :: String -> Aff Result
plain = node [] "output"

-- | The same, where the explorer comes before everything else.
exploring :: String -> Aff Result
exploring = exploringIn "output"

-- | The same, for what is in another folder.
exploringIn :: String -> String -> Aff Result
exploringIn = node [ "--import", "./cli/explore/orders.js", "--import", "./cli/explore/watch.js" ]

node :: Array String -> String -> String -> Aff Result
node options folder name = run "node" (options <> [ "--input-type=module", "--eval", "import { main } from './" <> folder <> "/" <> name <> "/index.js'; main()" ])

models :: Aff Result
models = run "node" [ "test/models.js" ]
