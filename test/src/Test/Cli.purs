-- | Runs the checker on the examples, which all hold, and on the bogus theorems and checks,
-- | which don't.
module Test.Cli where

import Prelude

import Control.Parallel (parSequence_, parallel, sequential)
import Control.Promise (Promise, toAffE)
import Data.Argonaut.Core (stringify)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (any, filter, index, length, mapMaybe)
import Data.Either (Either(..))
import Data.Foldable (for_)
import Data.Maybe (isJust)
import Data.String (Pattern(..), contains, joinWith, split, stripPrefix)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import PursProve.Check (judge)
import PursProve.CoreFn (QName(..), showQName)
import PursProve.Run (run)
import Test.Report (equal, holds, report, test)

main :: Effect Unit
main = report $ parSequence_
  [ test "every example holds, and what is proved about them is true in JavaScript" do
      { status, text } <- check "test-examples" [ "-p", "prove-examples" ]
      equal text 0 status
      holds ("orders that make no difference aren't left out:\n" <> text) (not (contains (Pattern "count too") text))
      holds ("mutually recursive partial functions are both reported:\n" <> text)
        (contains (Pattern "Retries.ping") text && contains (Pattern "Retries.pong") text)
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
      -- Targeted loading only opens the requested module, not unrelated proof modules.
      openedUnrelated <- liftEffect (fileExists ".purs-prove/test-samples/.prove/open/Bogus.Ints.purs")
      equal "should not open unrelated modules" false openedUnrelated
  , test "Check.judge anchors axiom checks and only suppresses cascade errors after an earlier error" do
      let
        loc name = { path: "M.purs", pos: { line: 1, column: 1 }, name: QName "M" name }
        thm = loc "t"
        output = { lines: [ { text: "def bad", loc: loc "bad" }, { text: "theorem t", loc: thm } ], rejected: [], assumed: [] }
        jsonLines = joinWith "\n" <<< map (stringify <<< encodeJson)
        info line msg = { severity: "information", data: msg, pos: { line } }
        err line msg = { severity: "error", data: msg, pos: { line } }
        runJudge msgs = judge [ "header" ] [ thm ] output (jsonLines msgs)
      -- Valid standard axiom messages (including wrapped multi-axiom output) prove the theorem.
      case runJudge [ info 4 "'«PS-».M.t' depends on axioms: [propext,\n Classical.choice, Quot.sound]" ] of
        Right r -> equal "standard axioms accepted" [ "M.t" ] (map showQName r.proved)
        Left e -> holds ("unexpected error: " <> e) false
      -- Unanchored / non-standard axiom text must not count as proved.
      for_
        [ "prefix '«PS-».M.t' does not depend on any axioms"
        , "'«PS-».M.t' does not depend on any axioms (extra)"
        , "'«PS-».M.t' depends on axioms: [propext, sorryAx]"
        , "'«PS-».M.t' depends on axioms: []"
        , "'«PS-».M.other' does not depend on any axioms"
        ]
        \badMsg ->
          case runJudge [ info 4 badMsg ] of
            Right r -> equal ("rejected axiom line: " <> badMsg) [] (map showQName r.proved)
            Left e -> holds ("unexpected error: " <> e) false
      -- An "Unknown ... «PS-»" error with no earlier Lean error is surfaced, not hidden.
      case runJudge [ err 3 "Unknown constant `«PS-».M.missing`" ] of
        Right r -> equal "first unknown error surfaced" [ "Unknown constant `missing`" ] (map _.message r.failures)
        Left e -> holds ("unexpected error: " <> e) false
      -- An "Unknown ... «PS-»" error after an earlier Lean error is suppressed as a cascade.
      case runJudge [ err 2 "missing cases", err 3 "Unknown constant `«PS-».M.bad`" ] of
        Right r -> equal "cascade suppressed after earlier error" [ "missing cases", "depends on something that wasn't proved" ] (map _.message r.failures)
        Left e -> holds ("unexpected error: " <> e) false
      -- Unsolved goal diagnostics clean up internal prefixes, operators, Proof helpers, dicts, and record constructors.
      let
        rawGoal = joinWith "\n"
          [ "unsolved goals"
          , "dictEq : «PS-».Data.Eq.Eq$Dict A"
          , "x y : Int32"
          , "b : Bool"
          , "⊢ «PS-».Proof.holds («PS-».Data.HeytingAlgebra.boolNot («PS-».Data.Eq.eqIntImpl x y))"
          ]
        expectedGoal = joinWith "\n"
          [ "not proved. What is left to show:"
          , "dictEq : Eq A"
          , "x y : Int32"
          , "b : Bool"
          , "⊢ holds (not ((==) x y))"
          ]
      case runJudge [ err 3 rawGoal ] of
        Right r -> equal "formats leaked Eq/boolNot/holds/Dict names" [ expectedGoal ] (map _.message r.failures)
        Left e -> holds ("unexpected error: " <> e) false
      let
        recordGoal = joinWith "\n"
          [ "unsolved goals"
          , "⊢ «PS-».Proof.equals («PS-».«{age, name}».mk 1 \"a\") («{age, name}».mk Int32.minValue \"b\")"
          ]
        expectedRecordGoal = joinWith "\n"
          [ "not proved. What is left to show:"
          , "⊢ (===) ({age, name} 1 \"a\") ({age, name} Int32.minValue \"b\")"
          ]
      case runJudge [ err 3 recordGoal ] of
        Right r -> equal "formats Proof.equals and record constructors while preserving Int32.*" [ expectedRecordGoal ] (map _.message r.failures)
        Left e -> holds ("unexpected error: " <> e) false
      case runJudge [ err 3 "unsolved goals\n⊢ «PS-».Data.Ord.«lessThan.Data.Ord.ordInt» x y = true" ] of
        Right r -> equal "strips specialized instance suffix" [ "not proved. What is left to show:\n⊢ lessThan x y = true" ] (map _.message r.failures)
        Left e -> holds ("unexpected error: " <> e) false
      case runJudge [ err 3 "unsolved goals\n⊢ Data.Array.sortBy dictOrd.compare xs.reverse = Data.Array.sortBy dictOrd.compare xs" ] of
        Right r -> equal "keeps function name when stripping module prefix" [ "not proved. What is left to show:\n⊢ sortBy dictOrd.compare xs.reverse = sortBy dictOrd.compare xs" ] (map _.message r.failures)
        Left e -> holds ("unexpected error: " <> e) false
  , test "CLI validates flags, reports missing modules, supports --version, and rebuilds missing olean" do
      ver <- run "node" [ "cli/dist/cli.js", "--version" ]
      equal ("--version failed: " <> ver.stderr) 0 ver.status
      holds ("--version output empty: " <> ver.stdout) (contains (Pattern ".") ver.stdout)

      neg <- run "node" [ "cli/dist/cli.js", "--orders", "-1" ]
      equal "negative --orders exits 2" 2 neg.status
      holds "negative --orders shows usage" (contains (Pattern "Usage:") neg.stderr)

      missing <- check "test-missing" [ "-p", "prove-examples", "NoSuch.Module" ]
      equal "missing module exits 2" 2 missing.status
      holds ("missing module named in error:\n" <> missing.text) (contains (Pattern "NoSuch.Module") missing.text)

      first <- check "test-olean" [ "-p", "prove-examples", "Loops.Proofs" ]
      equal first.text 0 first.status
      openBefore <- liftEffect (fileMtime ".purs-prove/test-olean/.prove/open/Loops.Proofs.purs")
      liftEffect (removeFile ".purs-prove/test-olean/.prove/ps_models.olean")
      second <- check "test-olean" [ "-p", "prove-examples", "Loops.Proofs" ]
      equal second.text 0 second.status
      openAfter <- liftEffect (fileMtime ".purs-prove/test-olean/.prove/open/Loops.Proofs.purs")
      equal "unchanged opened module is not rewritten" openBefore openAfter
      oleanExists <- liftEffect (fileExists ".purs-prove/test-olean/.prove/ps_models.olean")
      equal "ps_models.olean was regenerated" true oleanExists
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

foreign import removeFile :: String -> Effect Unit

foreign import fileExists :: String -> Effect Boolean

foreign import fileMtime :: String -> Effect Number
