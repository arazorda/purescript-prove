-- | Runs the checker on the examples, which all hold, and on the bogus theorems and checks,
-- | which don't.
module Test.Cli where

import Prelude

import Control.Parallel (parSequence_, parallel, sequential)
import Control.Promise (Promise, toAffE)
import Data.Array (any, filter, index, length, mapMaybe)
import Data.Foldable (for_)
import Data.Maybe (isJust)
import Data.String (Pattern(..), contains, split, stripPrefix)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import PursProve.Run (run)
import Test.Report (equal, holds, report, test)

main :: Effect Unit
main = report $ parSequence_
  [ test "every example holds, and what is proved about them is true in JavaScript" do
      { status, text } <- check "test-examples" [ "-p", "prove-examples" ]
      equal text 0 status
      holds ("orders that make no difference aren't left out:\n" <> text) (not (contains (Pattern "count too") text))
      modules <- liftEffect (modulesIn "examples/src")
      wrong <- toAffE (falseIn ".purs-prove/test-examples" (map _.name modules))
      equal "false in JavaScript" [] wrong
  , test "nothing bogus passes, and something in each module fails" do
      { named, text } <- check "test-bogus" [ "-p", "prove-bogus", "--states", "2000", "--orders", "2000" ]
      equal text [ "Bogus.Conjured.vacuous", "Bogus.Loops.fromNever", "Bogus.Private.visible" ] (named =<< [ "PROVED", "CHECKED", "SAMPLED" ])
      modules <- liftEffect (modulesIn "test/bogus/src")
      for_ modules \{ name } -> holds ("nothing failed in " <> name) (any (startsWith (name <> ".")) (named "FAILED"))
  , test "random runs are only taken when asked for" do
      { named, text } <- check "test-samples" [ "-p", "prove-bogus", "--states", "2000", "--orders", "2000", "--samples", "50", "Bogus.Large" ]
      equal text [ "Bogus.Large.counters", "Bogus.Large.crowd" ] (named "SAMPLED")
  , test "checks say the same after purs-backend-es" do
      parSequence_ $ [ { package: "examples", folder: "examples/src", limits: [] }, { package: "bogus", folder: "test/bogus/src", limits: [ "--states", "2000", "--orders", "2000" ] } ] <#> \{ package, folder, limits } -> do
        modules <- map _.name <<< filter _.checks <$> liftEffect (modulesIn folder)
        Tuple before after <- both \kind options -> check ("test-" <> package <> kind) ([ "-p", "prove-" <> package ] <> limits <> options <> modules)
        let verdicts { text } = filter (\line -> startsWith "CHECKED" line || startsWith "FAILED" line) (split (Pattern "\n") text)
        holds ("no checks in " <> package <> ":\n" <> before.text) (length (verdicts before) > 5)
        equal (package <> "\n" <> after.text) (verdicts before) (verdicts after)
  ]
  where
  both run = sequential (Tuple <$> parallel (run "-purs" []) <*> parallel (run "-es" [ "--backend-es" ]))

-- | Every check here has a folder of its own, because they run at the same time.
check :: String -> Array String -> Aff { status :: Int, text :: String, named :: String -> Array String }
check output args = run "node" ([ "cli/dist/cli.js", "--output", ".purs-prove/" <> output ] <> args) <#> \{ status, stdout, stderr } ->
  { status
  , text: stdout <> stderr
  , named: \verdict -> filter (startsWith verdict) (split (Pattern "\n") stdout) # mapMaybe \line -> index (filter (_ /= "") (split (Pattern " ") line)) 1
  }

startsWith :: String -> String -> Boolean
startsWith start = isJust <<< stripPrefix (Pattern start)

-- | And whether there are checks in them.
foreign import modulesIn :: String -> Effect (Array { name :: String, checks :: Boolean })

-- | What is `false` in the compiled modules in a folder.
foreign import falseIn :: String -> Array String -> Effect (Promise (Array String))
