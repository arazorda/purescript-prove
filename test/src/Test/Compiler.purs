-- | Unit tests for the compiler pipeline (`CoreFn`, `Elaborate`, `Infer`, `Tidy`, `Lean`, `Run`, `Main`).
module Test.Compiler where

import Prelude

import Data.Array as Array
import Data.Either (Either(..), isLeft, isRight)
import Data.Foldable (for_)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust, isNothing)
import Data.Set as Set
import Data.String (Pattern(..), contains, split, toLower)
import Data.Time.Duration (Milliseconds(..))
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, delay, error, forkAff, killFiber)
import PursProve.CoreFn (Binder(..), Expr(..), Literal(..), QName(..), apply', beta, freeLocals, global, noPos, substitute)
import PursProve.Docs (Ty(..))
import PursProve.Elaborate (closeRows, elaborate)
import PursProve.Env (fn, foralls, mkEnv, prim, record)
import PursProve.Explore (Kind(..), validate)
import PursProve.Infer (infer)
import PursProve.Lean (cacheName, modelsFailed, outputFiles)
import PursProve.Main (openSource, parseArgs)
import PursProve.Run (isInside, joinPath, run)
import PursProve.Tidy (tidy)
import Test.Report (equal, holds, report, test)

main :: Effect Unit
main = report do
  testCoreFn
  testInferAndElaborate
  testTidy
  testLean
  testRunCancellation
  testMainHelpers
  test "the explorer must account for each request exactly once" do
    let
      check name = { loc: { name: QName "M" name, path: "M.purs", pos: noPos }, kind: Orders }
      result name =
        { id: "request"
        , check: { module: "M", name, kind: "orders", limit: 5 }
        , verdict: "checked"
        , reason: "checked"
        , text: "1 order"
        , replay: Nothing
        , discovered: 0
        , expanded: 0
        }
      a = result "a"
      b = result "b"
      verify = validate "request" { orders: 5, states: 4, samples: 0, seed: 1 } [ check "a", check "b" ]
    holds "complete" (isRight (verify [ a, b ]))
    for_
      [ [ a ]
      , [ a, a ]
      , [ a, b, b ]
      , [ b, a ]
      , [ a, b { id = "other" } ]
      , [ a, b { verdict = "unknown" } ]
      , [ a, b { check { kind = "states" } } ]
      ]
      \batch ->
        holds "reject missing, duplicate, extra, reordered or mismatched results" (isLeft (verify batch))

testCoreFn :: Aff Unit
testCoreFn = test "CoreFn scoping, substitution, and beta reduction" do
  -- `freeLocals` is scope-aware across `Abs`, `Let` (non-rec and rec), and `Case`.
  equal "free x alongside shadowed Abs x"
    [ "x" ]
    (freeLocals (App (Local "x") (Abs "x" (Local "x"))))

  equal "non-recursive Let keeps x free in RHS"
    [ "x" ]
    (freeLocals (Let { recursive: false, binds: [ mkBind "x" (Local "x") ] } (Local "x")))

  equal "recursive Let binds x in RHS and body"
    [ "y" ]
    (freeLocals (Let { recursive: true, binds: [ mkBind "x" (App (Local "x") (Local "y")) ] } (Local "x")))

  equal "Case binds pattern vars only in its own alternative"
    [ "z", "x" ]
    ( freeLocals
        ( Case [ Local "z" ]
            [ { binders: [ VarBinder "x" ], bodies: [ { guard: Just (Local "x"), expr: Local "x" } ] }
            , { binders: [ NullBinder ], bodies: [ { guard: Nothing, expr: Local "x" } ] }
            ]
        )
    )

  -- `substitute` stops under shadowing binders and avoids variable capture.
  holds "substitute respects Abs shadowing"
    (substitute "x" (Local "z") (Abs "x" (Local "x")) == Abs "x" (Local "x"))

  holds "substitute respects non-rec Let shadowing"
    ( substitute "x" (Local "z") (Let { recursive: false, binds: [ mkBind "x" (Local "x") ] } (Local "x"))
        == Let { recursive: false, binds: [ mkBind "x" (Local "z") ] } (Local "x")
    )

  holds "substitute respects rec Let shadowing"
    ( substitute "x" (Local "z") (Let { recursive: true, binds: [ mkBind "x" (Local "x") ] } (Local "x"))
        == Let { recursive: true, binds: [ mkBind "x" (Local "x") ] } (Local "x")
    )

  holds "substitute respects Case binder shadowing"
    ( substitute "x" (Local "z")
        ( Case [ Local "x" ]
            [ { binders: [ VarBinder "x" ], bodies: [ { guard: Just (Local "x"), expr: Local "x" } ] } ]
        )
        == Case [ Local "z" ]
          [ { binders: [ VarBinder "x" ], bodies: [ { guard: Just (Local "x"), expr: Local "x" } ] } ]
    )

  holds "substitute avoids capture under Abs"
    (substitute "y" (Local "x") (Abs "x" (App (Local "y") (Local "x"))) == Abs "x'" (App (Local "x") (Local "x'")))

  holds "substitute avoids capture under non-rec Let"
    ( substitute "y" (Local "x") (Let { recursive: false, binds: [ mkBind "x" (Local "y") ] } (App (Local "x") (Local "y")))
        == Let { recursive: false, binds: [ mkBind "x'" (Local "x") ] } (App (Local "x'") (Local "x"))
    )

  holds "substitute avoids capture under Case"
    ( substitute "y" (Local "x")
        ( Case [ Local "y" ]
            [ { binders: [ VarBinder "x" ], bodies: [ { guard: Just (Local "y"), expr: App (Local "x") (Local "y") } ] } ]
        )
        == Case [ Local "x" ]
          [ { binders: [ VarBinder "x'" ], bodies: [ { guard: Just (Local "x"), expr: App (Local "x'") (Local "x") } ] } ]
    )

  -- `beta` does not clobber bound vars inside args or capture free vars.
  let
    innerArg = Abs "x'" (App (Local "g") (Local "x'"))
    step1 = beta (Abs "y" (Abs "x" (App (Local "y") (Local "x")))) [ innerArg ]
    step2 = beta step1 [ Local "z" ]
  holds "nested beta does not clobber inner bound x'" (step2 == App innerArg (Local "z"))

  let
    sameNameArg = Abs "x" (App (Local "g") (Local "x"))
    sameStep = beta (beta (Abs "y" (Abs "x" (App (Local "y") (Local "x")))) [ sameNameArg ]) [ Local "z" ]
  holds "nested beta preserves inner shadowing x" (sameStep == App sameNameArg (Local "z"))

  holds "beta avoids capturing free x"
    (beta (Abs "y" (Abs "x" (App (Local "y") (Local "x")))) [ Local "x" ] == Abs "x'" (App (Local "x") (Local "x'")))

testInferAndElaborate :: Aff Unit
testInferAndElaborate = test "Infer and Elaborate handle foralls, rows, quoted bars, and sibling locals" do
  let emptyEnv = mkEnv Set.empty Map.empty

  -- `TForAll` unification rejects mismatched quantifier lengths.
  let
    fType = foralls [ "a" ] (fn (TVar "a") (TVar "a"))
    gType = foralls [ "a", "b" ] (fn (TVar "a") (TVar "b"))
    mismatchExpr = Abs "f" (Local "f")
    mismatchType = fn fType gType
  holds "TForAll length mismatch fails" (isLeft (infer emptyEnv mismatchType mismatchExpr))

  -- `unifyRows` with identical row tail metavar `{ a :: Int | ?r0 } ~ { b :: String | ?r0 }`
  -- terminates cleanly with an error instead of recursing forever.
  let
    hType = foralls [ "r" ] (fn (record [ Tuple "a" (prim "Int") ] (TVar "r")) (record [ Tuple "b" (prim "String") ] (TVar "r")))
    sameTailMetaExpr = Abs "h" (Abs "x" (Lit (ArrayLit [ Local "x", App (Local "h") (Local "x") ])))
    sameTailMetaType = foralls [ "u", "v" ] (fn hType (fn (TVar "u") (TApp (prim "Array") (TVar "v"))))
  holds "unifyRows rejects differing fields with same row metavar without looping" (isLeft (infer emptyEnv sameTailMetaType sameTailMetaExpr))

  -- `unifyRows` with reordered identical fields and same row metavar succeeds.
  let
    swapType = foralls [ "r" ] (fn (record [ Tuple "a" (prim "Int"), Tuple "b" (prim "String") ] (TVar "r")) (record [ Tuple "b" (prim "String"), Tuple "a" (prim "Int") ] (TVar "r")))
    swapExpr = Abs "x" (Local "x")
  holds "unifyRows accepts reordered identical fields with same tail" (isRight (infer emptyEnv swapType swapExpr))

  -- `closeRows` avoids colliding with quoted labels starting with `|`.
  let
    quotedBar = foralls [ "r" ] (fn (record [ Tuple "|r" (prim "Int") ] (TVar "r")) (prim "Int"))
    expectedBar = foralls [ "r" ] (fn (record [ Tuple "|r" (prim "Int"), Tuple "||r" (TVar "r") ] TRowEmpty) (prim "Int"))
  holds "closeRows avoids |r collision" (closeRows quotedBar == expectedBar)

  let
    doubleBar = foralls [ "r" ] (fn (record [ Tuple "|r" (prim "Int"), Tuple "||r" (prim "String") ] (TVar "r")) (prim "Int"))
    expectedTriple = foralls [ "r" ] (fn (record [ Tuple "|r" (prim "Int"), Tuple "||r" (prim "String"), Tuple "|||r" (TVar "r") ] TRowEmpty) (prim "Int"))
  holds "closeRows skips both |r and ||r" (closeRows doubleBar == expectedTriple)

  -- Sibling local recursive `where go` functions with different types lift to distinct names and types.
  let
    goInt = Abs "n"
      ( Case [ Local "n" ]
          [ { binders: [ LitBinder (IntLit "0") ], bodies: [ { guard: Nothing, expr: Lit (IntLit "0") } ] }
          , { binders: [ NullBinder ], bodies: [ { guard: Nothing, expr: App (Local "go") (Local "n") } ] }
          ]
      )
    goStr = Abs "s"
      ( Case [ Local "s" ]
          [ { binders: [ LitBinder (StringLit "") ], bodies: [ { guard: Nothing, expr: Lit (IntLit "1") } ] }
          , { binders: [ NullBinder ], bodies: [ { guard: Nothing, expr: App (Local "go") (Local "s") } ] }
          ]
      )
    siblingExpr = Abs "b"
      ( Case [ Local "b" ]
          [ { binders: [ LitBinder (BoolLit true) ]
            , bodies:
                [ { guard: Nothing
                  , expr: Let { recursive: true, binds: [ mkBind "go" goInt ] } (App (Local "go") (Lit (IntLit "0")))
                  }
                ]
            }
          , { binders: [ LitBinder (BoolLit false) ]
            , bodies:
                [ { guard: Nothing
                  , expr: Let { recursive: true, binds: [ mkBind "go" goStr ] } (App (Local "go") (Lit (StringLit "hi")))
                  }
                ]
            }
          ]
      )
    def = { name: QName "M" "f", pos: noPos, type_: fn (prim "Boolean") (prim "Int"), expr: siblingExpr }
  case elaborate emptyEnv def of
    Left reason -> holds ("elaborate sibling where go failed: " <> reason) false
    Right { definitions } -> do
      equal "sibling where go produces 3 distinct definitions" 3 (Array.length (Array.nub (map _.name definitions)))
      holds "lifted types preserve Int -> Int and String -> Int"
        (map _.type_ (Array.drop 1 definitions) == [ fn (prim "Int") (prim "Int"), fn (prim "String") (prim "Int") ])

testTidy :: Aff Unit
testTidy = test "Tidy handles runFn0 and uncurried functions" do
  let emptyEnv = mkEnv Set.empty Map.empty
  let unitVal = global "Data.Unit" "unit"
  let mk0 = global "Data.Function.Uncurried" "mkFn0"
  let run0 = global "Data.Function.Uncurried" "runFn0"
  let mk2 = global "Data.Function.Uncurried" "mkFn2"
  let run2 = global "Data.Function.Uncurried" "runFn2"
  let mkEff1 = global "Effect.Uncurried" "mkEffectFn1"
  let runEff1 = global "Effect.Uncurried" "runEffectFn1"
  let fnBody = Abs "_" (Lit (IntLit "42"))

  holds "runFn0 applies Data.Unit.unit"
    (tidy emptyEnv (App run0 (Local "f")) == App (Local "f") unitVal)

  holds "runFn0 (mkFn0 \\_ -> 42)"
    (tidy emptyEnv (App run0 (App mk0 fnBody)) == App fnBody unitVal)

  holds "runFn0 returning a function applies unit first"
    (tidy emptyEnv (apply' run0 [ Local "f", Local "x" ]) == App (App (Local "f") unitVal) (Local "x"))

  holds "mkFn0 leaves thunk as Unit -> a"
    (tidy emptyEnv (App mk0 fnBody) == fnBody)

  holds "runFn2 (mkFn2 f) a b"
    (tidy emptyEnv (apply' run2 [ App mk2 (Local "f"), Local "a", Local "b" ]) == apply' (Local "f") [ Local "a", Local "b" ])

  holds "runEffectFn1 (mkEffectFn1 f) a"
    (tidy emptyEnv (apply' runEff1 [ App mkEff1 (Local "f"), Local "a" ]) == App (Local "f") (Local "a"))

testLean :: Aff Unit
testLean = test "Lean diagnostics and output file checks" do
  equal "empty ok output passes" false (modelsFailed { status: 0, stdout: "" })
  equal "warnings and info do not fail ps_models" false
    (modelsFailed { status: 0, stdout: "{\"severity\":\"warning\",\"data\":\"unused\"}\n{\"severity\":\"information\",\"data\":\"ok\"}\n" })
  equal "error diagnostic fails ps_models" true
    (modelsFailed { status: 0, stdout: "{\"severity\":\"error\",\"data\":\"boom\"}\n" })
  equal "non-zero exit fails even with only warnings" true
    (modelsFailed { status: 1, stdout: "{\"severity\":\"warning\",\"data\":\"unused\"}\n" })
  equal "unparseable stdout fails ps_models" true
    (modelsFailed { status: 0, stdout: "not json" })

  equal "extracts -o output files"
    [ "/tmp/ps_models.olean" ]
    (outputFiles [ "-o", "/tmp/ps_models.olean" ])
  equal "extracts --olean= output files"
    [ "/tmp/ps_models.olean" ]
    (outputFiles [ "--olean=/tmp/ps_models.olean" ])
  -- Many file systems don't tell upper from lower case.
  let files = [ QName "M" "plusOne", QName "M" "plusone", QName "M" "plus_one", QName "M" "plus'one", QName "M.P" "lusone", QName "Mp" "lusone" ]
  equal "each theorem has a file of its own" (Array.length files) (Array.length (Array.nub (map (toLower <<< cacheName) files)))
  equal "no output flags yields empty"
    []
    (outputFiles [])

testRunCancellation :: Aff Unit
testRunCancellation = test "Run cancels running and queued child processes cleanly" do
  -- Launch several long sleeps (enough to both occupy running slots and queue items) and cancel all of them.
  fibers <- traverse (\_ -> forkAff (run "node" [ "-e", "setTimeout(() => {}, 30000)" ])) (Array.replicate 8 unit)
  delay (Milliseconds 100.0)
  for_ fibers (killFiber (error "cancelled"))
  -- After cancelling everything, a quick command should run immediately without being blocked by leaked slots.
  { status, stdout } <- run "node" [ "-e", "process.stdout.write('alive')" ]
  equal "run still works after cancellation" 0 status
  equal "stdout after cancellation" "alive" stdout

testMainHelpers :: Aff Unit
testMainHelpers = test "Main module header scanner, CLI flag parsing, and path helpers" do
  let
    tricky =
      """-- leading comment
{- outer {- nested module Fake (x) where -} comment -}
module Foo.Bar
  -- comment before exports
  ( alpha -- comment with ) inside
  , beta {- nested {- ) -} comment -}
  , Gamma(..)
  ) -- comment between exports and where
  {- block comment
     before where -}
  where
x :: Int
x = 1
"""
  case openSource tricky of
    Nothing -> holds "openSource should parse tricky module header" false
    Just opened -> do
      equal "preserves exact line count"
        (Array.length (split (Pattern "\n") tricky))
        (Array.length (split (Pattern "\n") opened))
      holds "adds PursProveOpen prefix" (contains (Pattern "module PursProveOpen.Foo.Bar") opened)
      holds "strips export list" (not (contains (Pattern "Gamma") opened))
      holds "preserves where and body" (contains (Pattern "where\nx :: Int\nx = 1") opened)

  equal "tight export list without spaces separates name and where"
    (Just "module PursProveOpen.Foo where\nx = 1\n")
    (openSource "module Foo(a, b)where\nx = 1\n")

  let
    noExports = "module Foo.Baz {- comment -}\n  where\nx = 1\n"
  equal "module without export list keeps comments and lines"
    (Just "module PursProveOpen.Foo.Baz {- comment -}\n  where\nx = 1\n")
    (openSource noExports)

  equal "rejects unclosed block comment" Nothing (openSource "{- unclosed\nmodule Foo where\n")
  equal "rejects unclosed export list" Nothing (openSource "module Foo (a, b where\n")

  holds "rejects negative --orders" (isNothing (parseArgs [ "--orders", "-1" ]))
  holds "rejects negative --states" (isNothing (parseArgs [ "--states", "-5" ]))
  holds "rejects negative --samples" (isNothing (parseArgs [ "--samples", "-1" ]))
  holds "accepts zero limits" (isJust (parseArgs [ "--orders", "0", "--states", "0", "--samples", "0" ]))
  holds "accepts negative --seed" (isJust (parseArgs [ "--seed", "-1" ]))

  equal "joinPath strips duplicate slashes" "a/b/c" (joinPath [ "a/", "b/", "c" ])
  holds "isInside matches child file" (isInside "examples/src/" "examples/src/Features.purs")
  holds "isInside rejects sibling prefix" (not (isInside "examples/src" "examples/src2/Features.purs"))

mkBind :: String -> Expr -> { name :: String, pos :: { line :: Int, column :: Int }, dictionary :: Boolean, expr :: Expr }
mkBind name expr = { name, pos: noPos, dictionary: false, expr }
