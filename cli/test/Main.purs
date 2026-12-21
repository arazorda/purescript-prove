module Test.Main (main) where

import Prelude

import Data.Array (all, concatMap, filter, mapMaybe, nub, null, (\\))
import Data.Array as Array
import Data.Int as Int
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Number (abs)
import Data.String as String
import Data.Traversable (for, for_)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (log)
import Effect.Exception (throw)
import Edges.Proofs as Edges
import Features.Proofs as Features
import Library.Proofs as Library
import Loops.Proofs as Loops
import Node.Encoding (Encoding(..))
import Node.FS.Sync (readTextFile, writeTextFile)
import Node.Process as Process
import Numbers.Proofs as Numbers
import PursProve.CoreFn (QName(..))
import PursProve.Lean (foreignModel, header)
import PursProve.Run (run)
import Sorting.Proofs as Sorting

main :: Effect Unit
main = do
  results <- for
    [ Tuple "every example is proved" examplesHold
    , Tuple "every bogus theorem is rejected" bogusFails
    , Tuple "what is proved about the examples is true in JavaScript" factsHold
    , Tuple "the model of Int agrees with JavaScript" intModel
    ]
    \(Tuple name test) -> do
      problems <- test
      log ((if null problems then "ok    " else "FAIL  ") <> name)
      for_ problems \p -> log ("      " <> p)
      pure (null problems)
  unless (all identity results) (Process.exit' 1)

-- | Each test returns its problems.
type Test = Effect (Array String)

prove :: String -> Effect { status :: Int, proved :: Array String, failed :: Array String, text :: String }
prove package = do
  r <- run "node" [ "bin/purs-prove.js", "-p", package, "--output", ".purs-prove/test-" <> package ]
  let
    lines = String.split (String.Pattern "\n") r.stdout
    named prefix = mapMaybe (String.stripPrefix (String.Pattern prefix)) lines
  pure { status: r.status, proved: named "PROVED  ", failed: named "FAILED  ", text: r.stdout <> r.stderr }

examplesHold :: Test
examplesHold = do
  r <- prove "prove-examples"
  pure
    if r.status == 0 && null r.failed && Array.length r.proved > 20 then []
    else [ r.text ]

bogusFails :: Test
bogusFails = do
  r <- prove "prove-bogus"
  let
    modules =
      [ "Arrays"
      , "BigProduct"
      , "Circular"
      , "CircularPair"
      , "Coerced"
      , "Conjured"
      , "DivOverflow"
      , "Effects"
      , "Endless"
      , "FalseLaw"
      , "Foreign"
      , "ForeignType"
      , "Hidden"
      , "Lawless"
      , "Leaning"
      , "Loops"
      , "LostElement"
      , "Numbers"
      , "Private"
      , "Records"
      , "SelfReference"
      , "WrapAround"
      ]
    failedModules = nub (map (fromMaybe "" <<< flip Array.index 1 <<< String.split (String.Pattern ".")) r.failed)
  pure
    ( (if r.status == 1 then [] else [ "exit status " <> show r.status <> "\n" <> r.text ])
        <> map (_ <> " was proved") ((r.proved \\ [ "Bogus.Private.visible", "Bogus.Conjured.vacuous", "Bogus.Loops.fromNever" ]))
        <> map (_ <> " wasn't reported") (modules \\ failedModules)
    )

factsHold :: Test
factsHold = pure (mapMaybe (\(Tuple name fact) -> if fact then Nothing else Just (name <> " is false")) facts)
  where
  facts =
    [ Tuple "casesFallThrough" Features.casesFallThrough
    , Tuple "literals" Features.literals
    , Tuple "arithmetic" Features.arithmetic
    , Tuple "libraries" Features.libraries
    , Tuple "indexing" Edges.indexing
    , Tuple "slicing" Edges.slicing
    , Tuple "building" Edges.building
    , Tuple "comparing" Edges.comparing
    , Tuple "folding" Edges.folding
    , Tuple "strings" Edges.strings
    , Tuple "numbers" Edges.numbers
    , Tuple "rounding" Numbers.rounding
    , Tuple "loops" Loops.loops
    , Tuple "arrays" Library.arrays
    , Tuple "lists" Library.lists
    , Tuple "sorting" Sorting.sorting
    ]

-- | Runs each modelled operation in Lean and in JavaScript on the values where
-- | they are most likely to differ.
intModel :: Test
intModel = concatMap identity <$> for operations \op -> do
  model <- case foreignModel op.name of
    Just m -> pure m
    Nothing -> throw "missing model"
  let
    cases = filter op.known pairs
    file = ".purs-prove/IntModel.lean"
    term { x, y } = "(" <> model <> " (" <> show x <> ") (" <> show y <> "))"
  writeTextFile UTF8 file
    (String.joinWith "\n" (header <> [ "#eval IO.println (toString [" <> String.joinWith ", " (map term cases) <> "])" ]))
  toolchain <- String.trim <$> readTextFile UTF8 "lean-toolchain"
  r <- run "elan" [ "run", toolchain, "lean", file ]
  let
    lean = String.split (String.Pattern ", ") (String.replaceAll (String.Pattern "[") (String.Replacement "") (String.replaceAll (String.Pattern "]") (String.Replacement "") (String.trim r.stdout)))
    js = map (\{ x, y } -> op.js x y) cases
  pure
    if Array.length lean /= Array.length js then [ "Lean said: " <> String.take 500 (r.stdout <> r.stderr) ]
    else Array.zipWith Tuple cases (Array.zipWith Tuple lean js) # mapMaybe \(Tuple { x, y } (Tuple l j)) ->
      if l == j then Nothing else Just (op.label <> " " <> show x <> " " <> show y <> ": Lean " <> l <> ", JavaScript " <> j)
  where
  values = [ 0, 1, -1, 2, -2, 3, -3, 7, -7, 10, 46341, 65536, -65536, 94906267, 2147483646, 2147483647, -2147483647, bottom ]
  pairs = { x: _, y: _ } <$> values <*> values
  everywhere _ = true
  operations =
    [ { label: "add", name: QName "Data.Semiring" "intAdd", js: \x y -> show (x + y), known: everywhere }
    , { label: "sub", name: QName "Data.Ring" "intSub", js: \x y -> show (x - y), known: everywhere }
    , { label: "mul", name: QName "Data.Semiring" "intMul", js: \x y -> show (x * y), known: \{ x, y } -> abs (Int.toNumber x * Int.toNumber y) <= 9007199254740992.0 }
    , { label: "div", name: QName "Data.EuclideanRing" "intDiv", js: \x y -> show (x / y), known: \{ x, y } -> not (x == bottom && y == -1) }
    , { label: "mod", name: QName "Data.EuclideanRing" "intMod", js: \x y -> show (x `mod` y), known: everywhere }
    , { label: "eq", name: QName "Data.Eq" "eqIntImpl", js: \x y -> show (x == y), known: everywhere }
    ]
