-- | Compares what `purs-backend-es` makes with what `purs` does. Test.Cli does that for checks.
module Test.Backend where

import Prelude

import Control.Parallel (parSequence_, parallel, sequential)
import Control.Promise (Promise, toAffE)
import Data.Argonaut.Decode (decodeJson, parseJson, printJsonDecodeError)
import Data.Array (concat, filter)
import Data.Either (either)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Class (liftEffect)
import PursProve.Run (run)
import Test.Process (exploring, exploringIn)
import Test.Report (equal, fails, holds, report, test)

main :: Effect Unit
main = report do
  test "code that changes something in an unknown way isn't taken for harmless" do
    equal "known" []
      ( filter (not <<< isKnown)
          [ "const a = {value: 0}; const f = () => a.value = a.value + 1;"
          , "const f = () => { let a = 0; return () => a = 1; };"
          , "const f = o => () => o[\"a\"] = 1;"
          , "const f = x => { switch (x) { case 0: return 1; case 1: { let a = 0; return () => a = 2; } default: return 3; } };"
          , "const f = x => { switch (x) { case 0: let a = 0; return () => a = 1; case 1: a = 2; break; } };"
          , "const f = g => { try { return g(); } catch (e) { return e; } finally { ; } };"
          , "const f = g => { try { return g(); } catch { return 0; } };"
          , "const f = () => { let loop = 0; loop: while (loop < 3) { loop = loop + 1; continue loop; } return () => loop = 4; };"
          , "const f = () => { let a = 0; do { a = (a + 1, a + 2); ; } while (a < 5); return () => a = 0; };"
          , "const f = xs => { let n = 0; for (const x of xs) n = n + x; return n; };"
          ]
      )
    equal "unknown" []
      ( filter isKnown
          [ "const a = {value: 0}; const f = () => a.value++;"
          , "const a = {value: 0}; const f = () => a.value += 1;"
          , "const f = () => { let a = 0; return () => a++; };"
          , "const f = () => { let a = 0; a++; return () => a; };"
          , "const f = (x) => () => x++;"
          , "const f = () => { var a = 0; return () => a++; };"
          , "const f = () => { var a = 0; return () => { const b = a; a = b + 1; }; };"
          , "const f = xs => { for (let x of xs) { const g = () => x = 1; } };"
          , "const f = xs => { let x = 0; for (x of xs) {} return () => x; };"
          , "const f = xs => { for (var x of xs) { const g = () => x; } };"
          , "const f = g => { try { g(); } catch (e) { return () => e = 1; } };"
          , "const f = g => { try { g(); } catch ({ message }) { return message; } };"
          , "const f = () => b = 1;"
          , "const f = ({a}) => a;"
          , "const f = a => ([a.value] = [1]);"
          , "const f = async a => a;"
          , "class A {}"
          , "const ="
          ]
      )
  { stdout, stderr } <- run "spago" [ "sources", "--json", "-p", "prove-test" ]
  sources <- either (fails <<< (stderr <> _) <<< printJsonDecodeError) pure (decodeJson =<< parseJson stdout)
  liftEffect (compile sources)
  test "AST instrumentation handles reformatted runtime modules and rejects unknown code" do
    equal "Effect.Aff" "" =<< liftEffect (checkAstInstrumentation "Effect.Aff" "foreign.js")
    equal "Effect.AVar" "" =<< liftEffect (checkAstInstrumentation "Effect.AVar" "foreign.js")
    equal "Control.Monad.ST.Global" "" =<< liftEffect (checkAstInstrumentation "Control.Monad.ST.Global" "index.js")
  test "every order is tried if purs-backend-es is another one" do
    { unknown } <- toAffE (pretendingImpl "v9.9.9" (buildImpl [ "Test.Skipping" ]))
    equal "reasons" [ "`purs-backend-es` v9.9.9, which may do something that this doesn't know" ] (concat unknown)
  { folder, unknown } <- toAffE (buildImpl [ "Test.Skipping", "Test.Database.Model" ])
  equal "reasons" [] (concat unknown)
  parSequence_
    [ test "after purs-backend-es, leaving out orders that make no difference changes no outcome" do
        result <- exploringIn folder "Test.Skipping"
        equal (result.stdout <> result.stderr) 0 result.status
    , test "after purs-backend-es, transactions end in the same ways" do
        Tuple before after <- sequential (Tuple <$> parallel (exploring "Test.Database.Model") <*> parallel (exploringIn folder "Test.Database.Model"))
        equal (before.stderr <> after.stderr) { a: 0, b: 0 } { a: before.status, b: after.status }
        holds "they don't" (before.stdout == after.stdout)
    ]

foreign import compile :: Array String -> Effect Unit

-- | Says where it is, and what may be unknown about each of the modules.
foreign import buildImpl :: Array String -> Effect (Promise { folder :: String, unknown :: Array (Array String) })

-- | Runs it with something else as `purs-backend-es`, which only knows its version.
foreign import pretendingImpl :: forall a. String -> Effect (Promise a) -> Effect (Promise a)

-- | Whether it is clear when this code reads and writes something.
foreign import isKnown :: String -> Boolean

-- | Checks AST instrumentation on the compiled module, a reformatted copy, and invalid inputs.
foreign import checkAstInstrumentation :: String -> String -> Effect String
