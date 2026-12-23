-- | Turns Lean's verdict into one line per theorem and errors at PureScript positions,
-- | together with what the checks found.
module PursProve.Check (Failure, Report, judge, program, render) where

import Prelude

import Data.Argonaut.Decode (decodeJson, printJsonDecodeError)
import Data.Argonaut.Decode.Parser (parseJson)
import Data.Array (any, concatMap, elem, filter, find, index, length, mapMaybe, mapWithIndex, nubByEq, nubEq, null, partition)
import Data.Either (Either(..))
import Data.Maybe (Maybe(..), isJust, isNothing, maybe)
import Data.String (Pattern(..), Replacement(..), contains, joinWith, replaceAll, split, stripPrefix)
import Data.String.Regex (Regex, match, replace)
import Data.String.Regex.Flags (global, noFlags)
import Data.String.Regex.Unsafe (unsafeRegex)
import Data.Traversable (traverse)
import PursProve.CoreFn (QName, noPos, showQName)
import PursProve.Explore (Verdict(..))
import PursProve.Translate (Loc, Output)
import PursProve.Write (globalName)

type Failure = { loc :: Loc, message :: String }

-- | What two modules both rely on is in the reports of both.
type Report =
  { proved :: Array QName
  , failures :: Array Failure
  -- | Foreign functions nothing is known about, except that they are functions.
  , assumed :: Array QName
  -- | Functions that weren't shown to finish.
  , partial :: Array QName
  }

-- | The Lean file, which ends by asking what each theorem rests on.
program :: Array String -> Array Loc -> Output -> String
program header theorems output = joinWith "\n"
  (header <> map _.text output.lines <> map (\t -> "#print axioms " <> globalName t.name) (accepted theorems output) <> [ "" ])

accepted :: Array Loc -> Output -> Array Loc
accepted theorems output = filter (\t -> not (elem t.name (map _.loc.name output.rejected))) theorems

-- | A theorem counts as proved only when Lean says which axioms it rests on, and they
-- | are all standard. One with an error rests on another.
judge :: Array String -> Array Loc -> Output -> String -> Either String Report
judge header theorems output stdout = case traverse (decodeJson <=< parseJson) (filter (_ /= "") (split (Pattern "\n") stdout)) of
  Left e -> Left ("Lean's output wasn't understood: " <> printJsonDecodeError e <> "\n" <> stdout)
  Right (messages :: Array { severity :: String, data :: String, pos :: { line :: Int } }) ->
    let
      before = length header
      locOf m = _.loc <$> index output.lines (m.pos.line - before - 1)
      isSound i name = maybe false (standardAxioms name <<< _.data) (find (\m -> m.pos.line == before + length output.lines + 1 + i && m.severity == "information") messages)
      { yes, no } = partition _.sound (mapWithIndex (\i loc -> { loc, sound: isSound i loc.name }) (accepted theorems output))
      rawErrors = filter (\m -> m.severity == "error") messages
      -- A definition that Lean refuses is unknown wherever it is used.
      errors = filter (\m -> not (contains (Pattern "Unknown") m.data && contains (Pattern "«PS-»") m.data && any (\e -> e.pos.line < m.pos.line) rawErrors)) rawErrors
      located = nubByEq (\a b -> a.loc == b.loc) (mapMaybe (\m -> locOf m <#> { loc: _, message: explain m.data }) errors)
      stray = filter (isNothing <<< locOf) errors
      failures = output.rejected <> located
      unexplained = filter (\t -> not (elem t.loc.name (map _.loc.name failures))) no
    in
      if null stray then Right
        { proved: map _.loc.name yes
        , failures: failures <> map (\{ loc } -> { loc, message: "depends on something that wasn't proved" }) unexplained
        , assumed: output.assumed
        , partial: mapMaybe (\m -> if m.data == "ps_partial" then _.name <$> locOf m else Nothing) messages
        }
      else Left ("Lean rejected the translation. This is a bug in purs-prove:\n" <> joinWith "\n" (map _.data stray))

-- | Whether this says that the theorem rests on nothing else.
standardAxioms :: QName -> String -> Boolean
standardAxioms name text = case stripPrefix (Pattern ("'" <> plain (globalName name) <> "' ")) (plain text) of
  Just rest -> isJust (match (unsafeRegex "^(?:does not depend on any axioms|depends on axioms: \\[(?:propext|Quot\\.sound|Classical\\.choice)(?:,\\s*(?:propext|Quot\\.sound|Classical\\.choice))*\\])$" noFlags) rest)
  Nothing -> false
  where
  -- Lean only quotes the parts of a name that need it.
  plain = replace (everywhere "[«»]") ""

-- | Lean's words for the failures that come from recursion, and plain names in goals.
explain :: String -> String
explain text = message
  where
  says words = contains (Pattern words) text
  message
    | says "termination" || says "to be monotone in its recursive calls" = "can't see that this recursion ends: some call isn't on a smaller part of an argument"
    | says "non positive occurrence" = "a type that contains functions from itself isn't supported, because it can be used to loop forever"
    | says "deterministic) timeout" = "gave up: the checker ran out of time on this step"
    | otherwise = plainNames (maybe text ("not proved. What is left to show:\n" <> _) (stripPrefix (Pattern "unsolved goals\n") text))

plainNames :: String -> String
plainNames =
  -- Clean internal record constructor syntax before generic prefix stripping removes the record shape.
  replace (everywhere "(?:«PS-»\\.)?«?(\\{[^»}]*\\})»?\\.mk\\b") "$1"
    >>> replace (everywhere "(?:«PS-»\\.)?«?Proof»?\\.«?equals»?\\b") "(===)"
    >>> replace (everywhere "(?:«PS-»\\.)?«?Proof»?\\.«?implies»?\\b") "(==>)"
    >>> replace (everywhere "(?:«PS-»\\.)?«?Proof»?\\.«?holds»?\\b") "holds"
    >>> replace (everywhere "«PS-»\\.(?:(?:«[^»]*»|[A-Za-z0-9_']+)\\.)*(«[^»]*»|[A-Za-z0-9_'✝]+)") "$1"
    -- Simplify specialized instance names like `«lessThan.Data.Ord.ordInt»` before stripping module prefixes.
    >>> replace (everywhere "«([a-z][A-Za-z0-9_']*)\\.(?:[A-Z][A-Za-z0-9_']*\\.)+[a-z][A-Za-z0-9_']*»") "$1"
    -- Lean leaves out the start of names from the module at hand.
    >>> replace (everywhere "\\b(?!Int32\\.|UInt16\\.)(?:[A-Z][A-Za-z0-9_']*\\.)+(?=[A-Za-z_«])") ""
    >>> replace (everywhere "[«»]") ""
    >>> replaceAll (Pattern "_root_.") (Replacement "")
    >>> replace (everywhere "\\b([A-Z][A-Za-z0-9_']*)\\$Dict\\b") "$1"
    >>> replace (everywhere "\\beq(?:Int|Number|Boolean|String|Char)Impl\\b") "(==)"
    >>> replace (everywhere "\\bboolNot\\b") "not"
    >>> replace (everywhere "\\bboolConj\\b") "(&&)"
    >>> replace (everywhere "\\bboolDisj\\b") "(||)"
    >>> replace (everywhere "\\b(?:int|num)Add\\b") "(+)"
    >>> replace (everywhere "\\b(?:int|num)Sub\\b") "(-)"
    >>> replace (everywhere "\\b(?:int|num)Mul\\b") "(*)"
    >>> replace (everywhere "\\b(?:int|num)Div\\b") "(/)"
    >>> replace (everywhere "\\bintMod\\b") "mod"
    >>> replace (everywhere "\\bconcat(?:String|Array)\\b") "(<>)"
    >>> replace (everywhere "\\barrayMap\\b") "map"

everywhere :: String -> Regex
everywhere pattern = unsafeRegex pattern global

render :: forall r. Report -> Array { loc :: Loc, verdict :: Verdict | r } -> { ok :: Boolean, text :: String }
render report checks = { ok: null failures, text: joinWith "\n" (lines <> concatMap detail failures <> trusted) }
  where
  lines = map (\n -> "PROVED  " <> showQName n) report.proved
    <> mapMaybe passed checks
    <> map (\n -> "FAILED  " <> showQName n) (nubEq (map _.loc.name failures))
  passed { loc, verdict } = case verdict of
    Checked amount -> Just ("CHECKED " <> showQName loc.name <> " (" <> amount <> ")")
    Sampled amount -> Just ("SAMPLED " <> showQName loc.name <> " (" <> amount <> ")")
    Failed _ -> Nothing
  failures = nubEq report.failures <> mapMaybe failed checks
  failed { loc, verdict } = case verdict of
    Failed message -> Just { loc, message }
    _ -> Nothing
  trusted = listed "Taken to be pure functions, because they are foreign: " (nubEq report.assumed)
    <> listed "May run forever for some arguments, and the proofs only cover the others: " (nubEq report.partial)
  listed what names = if null names then [] else [ "", what <> joinWith ", " (map showQName names) ]
  detail { loc, message } = [ "", loc.path <> place loc.pos <> "  " <> showQName loc.name ] <> map ("    " <> _) (split (Pattern "\n") message)
  place pos = if pos == noPos then "" else ":" <> show pos.line <> ":" <> show pos.column
