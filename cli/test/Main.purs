module Test.Main (main) where

import Prelude

import Data.Array (all, concat, filter, mapMaybe, nub, null, (\\))
import Data.Array as Array
import Data.Int as Int
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Number (abs)
import Data.String as String
import Data.Traversable (for, for_)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (log)
import Edges.Machines.Checks as EdgesOfMachines
import Edges.Numbers.Proofs as EdgesOfNumbers
import Edges.Proofs as Edges
import Edges.Strings.Proofs as EdgesOfStrings
import Features.Proofs as Features
import Library.Proofs as Library
import Loops.Proofs as Loops
import Node.Encoding (Encoding(..))
import Node.FS.Perms (mkPerms, all) as Perms
import Node.FS.Sync (mkdir', readTextFile, writeTextFile)
import Node.Process as Process
import Numbers.Proofs as Numbers
import PursProve.CoreFn (QName(..))
import PursProve.Lean (foreignModel, header)
import PursProve.Run (Command, Result, runAll)
import Records.Classes as Records
import Sorting.Proofs as Sorting

main :: Effect Unit
main = do
  int <- intModel
  let
    slow =
      [ { name: "every example is proved", command: prove "prove-examples", problems: examplesHold <<< verdict }
      , { name: "every bogus theorem is rejected", command: prove "prove-bogus", problems: bogusFails <<< verdict }
      , { name: "random runs find what is wrong far away"
        , command: { program: "node", args: [ "bin/purs-prove.js", "-p", "prove-bogus", "--output", ".purs-prove/test-samples", "--orders", "2000", "--states", "2000", "--samples", "500", "Bogus.Large" ] }
        , problems: samplesFind <<< verdict
        }
      , { name: "the model of Int agrees with JavaScript", command: int.command, problems: int.problems }
      , { name: "the other models agree with JavaScript on random inputs"
        , command: { program: "node", args: [ "--no-warnings", "cli/test/models.mjs" ] }
        , problems: outputLines
        }
      , { name: "checks try every order that can happen"
        , command: { program: "node", args: [ "cli/test/orders.mjs" ] }
        , problems: outputLines
        }
      , { name: "checks of machines agree with a simpler search"
        , command: { program: "node", args: [ "cli/test/states.mjs" ] }
        , problems: outputLines
        }
      ]
  facts <- report "what is proved about the examples is true in JavaScript" factsHold
  runAll (map _.command slow) \results -> do
    oks <- for (Array.zip slow results) \(Tuple test r) -> report test.name (test.problems r)
    unless (facts && all identity oks) (Process.exit' 1)

outputLines :: Result -> Array String
outputLines r = filter (_ /= "") (String.split (String.Pattern "\n") (r.stdout <> r.stderr)) <> (if r.status == 0 then [] else [ "exit status " <> show r.status ])

report :: String -> Array String -> Effect Boolean
report name problems = do
  log ((if null problems then "ok    " else "FAIL  ") <> name)
  for_ problems \p -> log ("      " <> p)
  pure (null problems)

prove :: String -> Command
prove package = { program: "node", args: [ "bin/purs-prove.js", "-p", package, "--output", ".purs-prove/test-" <> package ] }

type Verdict = { status :: Int, proved :: Array String, checked :: Array String, sampled :: Array String, failed :: Array String, text :: String }

verdict :: Result -> Verdict
verdict r = { status: r.status, proved: named "PROVED  ", checked: named "CHECKED ", sampled: named "SAMPLED ", failed: named "FAILED  ", text: r.stdout <> r.stderr }
  where
  named prefix = mapMaybe (String.stripPrefix (String.Pattern prefix)) (String.split (String.Pattern "\n") r.stdout)

examplesHold :: Verdict -> Array String
examplesHold r =
  if r.status == 0 && null r.failed && null r.sampled && Array.length r.proved > 100 && Array.length r.checked > 5 then []
  else [ r.text ]

samplesFind :: Verdict -> Array String
samplesFind r =
  if r.status == 1 && null r.checked && map name r.sampled == [ "largeButFine", "manyButFine" ] && r.failed == map ("Bogus.Large." <> _) [ "allAtOnce", "deepBug", "neverSeen", "stopsFarAway" ] then []
  else [ r.text ]
  where
  name line = fromMaybe line (String.stripPrefix (String.Pattern "Bogus.Large.") =<< Array.head (String.split (String.Pattern " (") line))

bogusFails :: Verdict -> Array String
bogusFails r =
  (if r.status == 1 then [] else [ "exit status " <> show r.status <> "\n" <> r.text ])
    <> map (_ <> " was proved") (r.proved \\ [ "Bogus.Private.visible", "Bogus.Conjured.vacuous", "Bogus.Loops.fromNever" ])
    <> map (_ <> " passed") (r.checked <> r.sampled)
    <> map (_ <> " wasn't reported") (modules \\ failedModules)
  where
  failedModules = nub (map (fromMaybe "" <<< flip Array.index 1 <<< String.split (String.Pattern ".")) r.failed)
  modules =
    [ "Affs"
    , "Arrays"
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
    , "Large"
    , "Leaning"
    , "Loops"
    , "LostElement"
    , "Machines"
    , "Numbers"
    , "Private"
    , "Races"
    , "Records"
    , "SelfReference"
    , "Strings"
    , "WrapAround"
    ]

factsHold :: Array String
factsHold = mapMaybe (\(Tuple name fact) -> if fact then Nothing else Just (name <> " is false")) facts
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
    , Tuple "valuesOfTypes" EdgesOfMachines.valuesOfTypes
    , Tuple "searching" EdgesOfStrings.searching
    , Tuple "splitting" EdgesOfStrings.splitting
    , Tuple "replacing" EdgesOfStrings.replacing
    , Tuple "points" EdgesOfStrings.points
    , Tuple "characters" EdgesOfStrings.characters
    , Tuple "shown" EdgesOfStrings.shown
    , Tuple "ints" EdgesOfNumbers.ints
    , Tuple "bits" EdgesOfNumbers.bits
    , Tuple "rounding" EdgesOfNumbers.rounding
    , Tuple "converting" EdgesOfNumbers.converting
    , Tuple "sorting" EdgesOfNumbers.sorting
    , Tuple "more" EdgesOfNumbers.more
    , Tuple "loops" Loops.loops
    , Tuple "arrays" Library.arrays
    , Tuple "lists" Library.lists
    , Tuple "sorting" Sorting.sorting
    , Tuple "classes" Records.classes
    ]

-- | Runs each modelled operation in Lean and in JavaScript on the values where
-- | they are most likely to differ.
intModel :: Effect { command :: Command, problems :: Result -> Array String }
intModel = do
  toolchain <- String.trim <$> readTextFile UTF8 "lean-toolchain"
  mkdir' ".purs-prove" { recursive: true, mode: Perms.mkPerms Perms.all Perms.all Perms.all }
  writeTextFile UTF8 file (String.joinWith "\n" (header <> map evaluate operations))
  pure { command: { program: "elan", args: [ "run", toolchain, "lean", file ] }, problems }
  where
  file = ".purs-prove/IntModel.lean"
  evaluate op = "#eval IO.println (toString [" <> String.joinWith ", " (map (\{ x, y } -> "(" <> fromMaybe "missing" (foreignModel op.name) <> " (" <> show x <> ") (" <> show y <> "))") (filter op.known pairs)) <> "])"
  problems r =
    if Array.length answers /= Array.length operations then [ "Lean said: " <> String.take 500 (r.stdout <> r.stderr) ]
    else concat (Array.zipWith compared operations answers)
    where
    answers = filter (_ /= "") (String.split (String.Pattern "\n") r.stdout)
  compared op answer =
    let
      cases = filter op.known pairs
      lean = String.split (String.Pattern ", ") (String.replaceAll (String.Pattern "[") (String.Replacement "") (String.replaceAll (String.Pattern "]") (String.Replacement "") answer))
      js = map (\{ x, y } -> op.js x y) cases
    in
      if Array.length lean /= Array.length js then [ op.label <> ": " <> String.take 500 answer ]
      else Array.zipWith Tuple cases (Array.zipWith Tuple lean js) # mapMaybe \(Tuple { x, y } (Tuple l j)) ->
        if l == j then Nothing else Just (op.label <> " " <> show x <> " " <> show y <> ": Lean " <> l <> ", JavaScript " <> j)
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
