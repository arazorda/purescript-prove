-- | Turns Lean's verdict into one line per theorem and errors at PureScript positions,
-- | together with what the checks found.
module PursProve.Check
  ( Failure
  , Report
  , judge
  , nothing
  , program
  , render
  , succeeded
  ) where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, printJsonDecodeError, (.:))
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Array (concatMap, elem, filter, find, index, mapMaybe, nubEq, null)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..), maybe)
import Data.String (Pattern(..), joinWith)
import Data.String as String
import Data.String.Regex as Regex
import Data.String.Regex.Flags (global, noFlags)
import Data.String.Regex.Unsafe (unsafeRegex)
import Data.Traversable (traverse)
import PursProve.CoreFn (QName(..), noPos, showQName)
import PursProve.Explore (Explored)
import PursProve.Lean (header, quote, root)
import PursProve.Translate (Loc, Output)

type Failure = { loc :: Loc, message :: String }

type Report =
  { proved :: Array QName
  , failures :: Array Failure
  -- | Foreign functions nothing is known about, except that they are functions.
  , assumed :: Array QName
  -- | Functions that weren't shown to finish.
  , partial :: Array QName
  }

type Message = { severity :: String, line :: Int, text :: String }

succeeded :: Report -> Explored -> Boolean
succeeded report explored = null report.failures && null explored.failures

-- | When there are no theorems.
nothing :: Report
nothing = { proved: [], failures: [], assumed: [], partial: [] }

-- | The theorems Lean is asked about, in the order it is asked.
accepted :: Array Loc -> Output -> Array Loc
accepted theorems output = filter (\t -> not (elem t.name (map _.loc.name output.rejected))) theorems

program :: Array Loc -> Output -> String
program theorems output = joinWith "\n"
  (header <> map _.text output.lines <> map (\t -> "#print axioms " <> leanName t.name) (accepted theorems output) <> [ "" ])

leanName :: QName -> String
leanName (QName home name) = root <> joinWith "." (map quote (String.split (Pattern ".") home)) <> "." <> quote name

-- | A theorem counts as proved only when Lean says which axioms it rests on, they
-- | are all standard, and no error points at it.
judge :: Array Loc -> Output -> String -> Either String Report
judge theorems output stdout = do
  messages <- case traverse decodeMessage (filter (_ /= "") (String.split (Pattern "\n") stdout)) of
    Left e -> Left ("Lean's output wasn't understood: " <> e <> "\n" <> stdout)
    Right ms -> Right ms
  let
    asked = accepted theorems output
    firstPrint = Array.length header + Array.length output.lines + 1
    locOf line = index output.lines (line - Array.length header - 1) >>= _.loc
    errors = filter (\m -> m.severity == "error") messages
    located = mapMaybe (\m -> locOf m.line <#> \loc -> { loc, message: m.text }) errors
    stray = filter (\m -> m.line < firstPrint && locOf m.line == Nothing) errors
    axiomsOf i = _.text <$> find (\m -> m.severity == "information" && m.line == firstPrint + i) messages
    verdicts = Array.mapWithIndex (\i t -> { loc: t, sound: maybe false standardAxioms (axiomsOf i) }) asked
    blamed = map _.loc.name located
    unproved = mapMaybe
      ( \v ->
          if v.sound || elem v.loc.name blamed then Nothing
          else Just { loc: v.loc, message: "depends on something that wasn't proved" }
      )
      verdicts
  if null stray then Right
    { proved: mapMaybe (\v -> if v.sound && not (elem v.loc.name blamed) then Just v.loc.name else Nothing) verdicts
    , failures: map (\r -> { loc: r.loc, message: r.reason }) output.rejected <> firstPerTheorem (map (\f -> f { message = explain f.message }) (causes located)) <> unproved
    , assumed: output.assumed
    , partial: nubEq (mapMaybe (\m -> if m.text == "ps_partial" then _.name <$> locOf m.line else Nothing) messages)
    }
  else Left ("Lean rejected the translation. This is a bug in purs-prove:\n" <> joinWith "\n" (map _.text stray))
  where
  -- A definition that Lean refuses is unknown wherever it is used.
  causes found = case filter (not <<< String.contains (Pattern "Unknown identifier `«PS-»") <<< _.message) found of
    [] -> found
    real -> real
  firstPerTheorem found = nubEq (map _.loc.name found) # concatMap \name ->
    let
      mine = filter (\f -> f.loc.name == name) found
    in
      filter (\f -> f.message /= "") (Array.nubBy (\a b -> compare a.loc.pos.line b.loc.pos.line) mine)

standardAxioms :: String -> Boolean
standardAxioms text = case Regex.match (unsafeRegex "depends on axioms: \\[([^\\]]*)\\]" noFlags) text of
  Just groups -> case Array.fromFoldable groups of
    [ _, Just names ] -> Array.all (\n -> elem (String.trim n) [ "propext", "Quot.sound", "Classical.choice" ]) (String.split (Pattern ",") names)
    _ -> false
  Nothing -> String.contains (Pattern "does not depend on any axioms") text

decodeMessage :: String -> Either String Message
decodeMessage line = case go =<< parseJson line of
  Left e -> Left (printJsonDecodeError e)
  Right m -> Right m
  where
  go :: Json -> Either JsonDecodeError Message
  go json = do
    o <- decodeJson json
    severity <- o .: "severity"
    pos <- o .: "pos"
    row <- pos .: "line"
    text <- o .: "data"
    pure { severity, line: row, text }

-- | Lean's words for the two failures that come from recursion, and plain names in goals.
explain :: String -> String
explain text
  | String.contains (Pattern "fail to show termination") text || String.contains (Pattern "failed to prove termination") text || String.contains (Pattern "`grind` has failed") text =
      "can't see that this recursion ends: some call isn't on a smaller part of an argument"
  | String.contains (Pattern "to be monotone in its recursive calls") text = explain "fail to show termination"
  | String.contains (Pattern "non positive occurrence") text = "a type that contains functions from itself isn't supported, because it can be used to loop forever"
  | String.contains (Pattern "deterministic) timeout") text = "gave up: the checker ran out of time on this step"
  | otherwise = tidy case String.stripPrefix (Pattern "unsolved goals\n") text of
      Just goal -> "not proved. What is left to show:\n" <> goal
      Nothing -> text

tidy :: String -> String
tidy =
  String.replaceAll (Pattern "_root_.") (String.Replacement "")
    <<< Regex.replace (unsafeRegex "[«»]" global) ""
    -- Lean leaves out the start of names from the module at hand.
    <<< Regex.replace (unsafeRegex "\\b(?!Int32\\.|UInt16\\.)(?:[A-Z][A-Za-z0-9_']*\\.)+(?=[A-Za-z_«])" global) ""
    <<< Regex.replace (unsafeRegex "«PS-»\\.(?:(?:«[^»]*»|[A-Za-z0-9_']+)\\.)*(«[^»]*»|[A-Za-z0-9_'✝]+)" global) "$1"

render :: Report -> Explored -> String
render report explored = joinWith "\n"
  ( map (\n -> "PROVED  " <> showQName n) report.proved
      <> map (\c -> "CHECKED " <> showQName c.name <> " (" <> c.amount <> ")") explored.checked
      <> map (\c -> "SAMPLED " <> showQName c.name <> " (" <> c.amount <> ")") explored.sampled
      <> map (\n -> "FAILED  " <> showQName n) failed
      <> concatMap detail failures
      <> trusted
  )
  where
  failures = report.failures <> explored.failures
  failed = nubEq (map _.loc.name failures)
  place pos = if pos == noPos then "" else ":" <> show pos.line <> ":" <> show pos.column
  trusted = listed "Taken to be pure functions, because they are foreign: " report.assumed
    <> listed "May run forever for some arguments, and the proofs only cover the others: " report.partial
    <> listed "Look at the time, and were only checked with the earliest time each step can have: " explored.timed
    <> listed "Weren't tried in full, so something may still be wrong with them: " (map _.name explored.sampled)
    <> listed "Have more states, which their `onlyWhile` leaves out: " explored.limited
  listed what names = if null names then [] else [ "", what <> joinWith ", " (map showQName names) ]
  detail f =
    [ "", f.loc.path <> place f.loc.pos <> "  " <> showQName f.loc.name ]
      <> map ("    " <> _) (String.split (Pattern "\n") f.message)
