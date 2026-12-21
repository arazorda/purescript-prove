-- | The edges of `Data.String`, which is mostly JavaScript.
module Edges.Strings.Proofs where

import Prelude

import Data.Maybe (Maybe(..))
import Data.String (Pattern(..), Replacement(..))
import Data.String as String
import Data.String.CodeUnits as Units
import Proof (Theorem, holds, qed, theorem)

searching :: Boolean
searching =
  Units.indexOf (Pattern "l") "hello" == Just 2
    && Units.indexOf (Pattern "lo") "hello" == Just 3
    && Units.indexOf (Pattern "") "hello" == Just 0
    && Units.indexOf (Pattern "") "" == Just 0
    && Units.indexOf (Pattern "x") "" == Nothing
    && Units.indexOf (Pattern "ab") "aab" == Just 1
    && Units.indexOf' (Pattern "l") 3 "hello" == Just 3
    && Units.indexOf' (Pattern "l") 4 "hello" == Nothing
    && Units.indexOf' (Pattern "") 5 "hello" == Just 5
    && Units.indexOf' (Pattern "") 6 "hello" == Nothing
    && Units.indexOf' (Pattern "h") (-1) "hello" == Nothing
    && Units.lastIndexOf (Pattern "l") "hello" == Just 3
    && Units.lastIndexOf (Pattern "") "hello" == Just 5
    && Units.lastIndexOf (Pattern "x") "hello" == Nothing
    && Units.lastIndexOf' (Pattern "l") 2 "hello" == Just 2
    && Units.lastIndexOf' (Pattern "ll") 2 "hello" == Just 2
    && Units.lastIndexOf' (Pattern "h") (-1) "hello" == Just 0
    && Units.lastIndexOf' (Pattern "l") 1 "hello" == Nothing
    && Units.lastIndexOf' (Pattern "") 9 "hello" == Just 5
    && String.contains (Pattern "ell") "hello"
    && String.stripPrefix (Pattern "he") "hello" == Just "llo"
    && String.stripSuffix (Pattern "he") "hello" == Nothing

searchingHolds :: Theorem
searchingHolds = theorem (holds searching) qed

splitting :: Boolean
splitting =
  String.split (Pattern ",") "a,b,,c" == [ "a", "b", "", "c" ]
    && String.split (Pattern ",") "" == [ "" ]
    && String.split (Pattern ",") "," == [ "", "" ]
    && String.split (Pattern "") "ab" == [ "a", "b" ]
    && String.split (Pattern "") "" == []
    && String.split (Pattern "aa") "aaab" == [ "", "ab" ]
    && String.joinWith ", " [ "a", "b" ] == "a, b"
    && String.joinWith ", " [] == ""
    && Units.slice 1 3 "hello" == "el"
    && Units.slice (-3) (-1) "hello" == "ll"
    && Units.slice 3 1 "hello" == ""
    && (Units.splitAt (-1) "ab").after == "ab"
    && (Units.splitAt 1 "ab").before == "a"
    && (Units.splitAt 9 "ab").before == "ab"
    && String.trim " \t\n a b \x3000\xFEFF" == "a b"
    && String.trim "\x200B" == "\x200B"

splittingHolds :: Theorem
splittingHolds = theorem (holds splitting) qed

replacing :: Boolean
replacing =
  String.replace (Pattern "a") (Replacement "b") "aa" == "ba"
    && String.replace (Pattern "") (Replacement "b") "aa" == "baa"
    && String.replace (Pattern "x") (Replacement "b") "aa" == "aa"
    && String.replaceAll (Pattern "a") (Replacement "bc") "aXa" == "bcXbc"
    && String.replaceAll (Pattern "aa") (Replacement "b") "aaa" == "ba"
    && String.replaceAll (Pattern "") (Replacement "-") "ab" == "-a-b-"
    && String.replaceAll (Pattern "") (Replacement "-") "" == "-"
    && String.replaceAll (Pattern ".") (Replacement "") "a.b.c" == "abc"

replacingHolds :: Theorem
replacingHolds = theorem (holds replacing) qed

-- | 😀 takes two code units, and half of it is a string too.
points :: Boolean
points =
  String.length "a😀b" == 3
    && String.take 2 "a😀b" == "a😀"
    && String.drop 2 "a😀b" == "b"
    && String.take (-1) "ab" == ""
    && String.codePointAt 1 "a😀b" == String.codePointAt 0 "😀"
    && String.codePointAt 3 "a😀b" == Nothing
    && String.codePointAt 4 "a😀b" == Nothing
    && String.indexOf (Pattern "b") "a😀b" == Just 2
    && String.toCodePointArray "a😀" == [ String.codePointFromChar 'a' ] <> String.toCodePointArray "😀"
    && String.fromCodePointArray (String.toCodePointArray "a😀b") == "a😀b"
    && String.singleton (String.codePointFromChar 'a') == "a"
    && String.countPrefix (_ == String.codePointFromChar 'a') "aab" == 2
    && String.length (Units.drop 1 "😀b") == 2
    && map _.tail (String.uncons "😀b") == Just "b"

pointsHold :: Theorem
pointsHold = theorem (holds points) qed

characters :: Boolean
characters =
  Units.charAt 1 "ab" == Just 'b'
    && Units.charAt 2 "ab" == Nothing
    && Units.charAt (-1) "ab" == Nothing
    && Units.toChar "a" == Just 'a'
    && Units.toChar "ab" == Nothing
    && Units.countPrefix (_ /= 'c') "abcab" == 2
    && Units.takeWhile (_ /= 'c') "abcab" == "ab"
    && Units.dropRight 1 "abc" == "ab"
    && map _.head (Units.uncons "abc") == Just 'a'

charactersHold :: Theorem
charactersHold = theorem (holds characters) qed

shown :: Boolean
shown =
  show "a\"b\\c" == "\"a\\\"b\\\\c\""
    && show "\n\t\x0007\x0001" == "\"\\n\\t\\a\\1\""
    && show "\x0000012" == "\"\\1\\&2\""
    && show "\n2" == "\"\\n2\""
    && show "\x007F" == "\"\\127\""
    && show 'a' == "'a'"
    && show '\'' == "'\\''"
    && show '"' == "'\"'"
    && show '\n' == "'\\n'"
    && show '\x0001' == "'\\1'"
    && show [ 1, -2 ] == "[1,-2]"
    && show ([] :: Array Int) == "[]"
    && show (Just "a") == "(Just \"a\")"

shownHolds :: Theorem
shownHolds = theorem (holds shown) qed
