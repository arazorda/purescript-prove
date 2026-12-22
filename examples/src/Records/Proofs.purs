module Records.Proofs where

import Prelude

import Proof (Theorem, qed, theorem, (===))
import Records (User, birthday, promote, rename)

renameTwice :: forall r. String -> String -> { name :: String | r } -> Theorem
renameTwice a b x = theorem (rename a (rename b x) === rename a x) qed

promoted :: User -> Theorem
promoted user = theorem (promote user === { name: "boss", age: user.age + 1 }) qed

orderDoesntMatter :: forall r. String -> { name :: String, age :: Int | r } -> Theorem
orderDoesntMatter name x = theorem (rename name (birthday x) === birthday (rename name x)) qed
