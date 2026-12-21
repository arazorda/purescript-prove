-- | `==`, `compare` and `show` for records.
module Records.Classes where

import Prelude

import Proof (Theorem, holds, qed, theorem, (===), (==>))
import Records (User)

equalUsers :: User -> User -> Theorem
equalUsers a b = theorem (holds (a == b) ==> (a === b)) qed

userEqualsItself :: User -> Theorem
userEqualsItself user = theorem (holds (user == user)) qed

classes :: Boolean
classes =
  show { name: "a", age: 1 } == "{ age: 1, name: \"a\" }"
    && show { a: [ { b: 1 } ] } == "{ a: [{ b: 1 }] }"
    && show {} == "{}"
    && {} == {}
    && { name: "a", age: 2 } > { name: "b", age: 1 }
    && { name: "a", age: 1 } < { name: "b", age: 1 }
    && compare { a: 1 } { a: 1 } == EQ
    && { a: { b: 1 } } /= { a: { b: 2 } }

classesHold :: Theorem
classesHold = theorem (holds classes) qed
