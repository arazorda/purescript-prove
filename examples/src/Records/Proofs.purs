module Records.Proofs where

import Prelude

import Proof (Theorem, qed, theorem, (===))
import Records (User, birthday, greet, nameOf, promote, rename)

nameAfterRename :: forall r. String -> { name :: String | r } -> Theorem
nameAfterRename name x = theorem (nameOf (rename name x) === name) qed

renameTwice :: forall r. String -> String -> { name :: String | r } -> Theorem
renameTwice a b x = theorem (rename a (rename b x) === rename a x) qed

ageKept :: String -> User -> Theorem
ageKept name user = theorem ((rename name user).age === user.age) qed

promoted :: User -> Theorem
promoted user = theorem (promote user === { name: "boss", age: user.age + 1 }) qed

greetsBoss :: User -> Theorem
greetsBoss user = theorem (greet (promote user) === "hello boss") qed

orderDoesntMatter :: forall r. String -> { name :: String, age :: Int | r } -> Theorem
orderDoesntMatter name x = theorem (rename name (birthday x) === birthday (rename name x)) qed
