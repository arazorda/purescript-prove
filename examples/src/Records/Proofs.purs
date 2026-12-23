module Records.Proofs where

import Prelude

import Proof (Theorem, holds, qed, theorem, (===), (==>))
import Records (Special, User, birthday, bumpSpecial, promote, rename)

renameTwice :: forall r. String -> String -> { name :: String | r } -> Theorem
renameTwice a b x = theorem (rename a (rename b x) === rename a x) qed

promoted :: User -> Theorem
promoted user = theorem (promote user === { name: "boss", age: user.age + 1 }) qed

orderDoesntMatter :: forall r. String -> { name :: String, age :: Int | r } -> Theorem
orderDoesntMatter name x = theorem (rename name (birthday x) === birthday (rename name x)) qed

specialSame :: Special -> Theorem
specialSame r = theorem (r === r) qed

specialEq :: Special -> Special -> Theorem
specialEq a b = theorem (holds (a == b) ==> (normalize a === normalize b)) qed

normalize :: Special -> Special
normalize r = { "a, b": r."a, b" + 0, "a»b": r."a»b" + 0, "a«b": r."a«b" + 0, "a\nb": r."a\nb" + 0, "a}b": r."a}b" + 0, "": r."" + 0 }

specialBumped :: Special -> Theorem
specialBumped r = theorem ((bumpSpecial r)."a\nb" === r."a\nb" + 1) qed

specialLabels :: Boolean
specialLabels =
  { "a, b": 1 } == { "a, b": 1 }
    && { "a, b": 1 } /= { "a, b": 2 }
    && { a: 1, b: 2 } == { a: 1, b: 2 }
    && { "a»b": 1, "a«b": 2, "a\nb": 3, "a}b": 4, "": 5 } == { "a»b": 1, "a«b": 2, "a\nb": 3, "a}b": 4, "": 5 }
    && show { "a, b": 1 } == "{ a, b: 1 }"
    && show { "a»b": 2, "a\nb": 3 } == "{ a\nb: 3, a»b: 2 }"
    && rename "x" { name: "y", "a, b": 1, "a»b": 2, "a\nb": 3 } == { name: "x", "a, b": 1, "a»b": 2, "a\nb": 3 }

specialLabelsHold :: Theorem
specialLabelsHold = theorem (holds specialLabels) qed
