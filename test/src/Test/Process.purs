-- | Tests run in a process each, because some of them replace timers and the like.
module Test.Process (Result, exploring, models, plain) where

import Prelude

import Effect.Aff (Aff)
import PursProve.Run (run)

type Result = { status :: Int, stdout :: String, stderr :: String }

-- | Runs the `main` of a module.
plain :: String -> Aff Result
plain = node []

-- | The same, where the explorer comes before everything else.
exploring :: String -> Aff Result
exploring = node [ "--import", "./cli/explore/orders.js", "--import", "./cli/explore/watch.js" ]

node :: Array String -> String -> Aff Result
node options name = run "node" (options <> [ "--input-type=module", "--eval", "import { main } from './output/" <> name <> "/index.js'; main()" ])

models :: Aff Result
models = run "node" [ "test/models.js" ]
