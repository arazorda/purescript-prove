-- | Functions over open records work for any record that has their fields.
module Records where

import Prelude

type Named r = { name :: String | r }

rename :: forall r. String -> Named r -> Named r
rename name x = x { name = name }

nameOf :: forall r. { name :: String | r } -> String
nameOf = _.name

greet :: forall r. { name :: String | r } -> String
greet x = "hello " <> nameOf x

type User = { name :: String, age :: Int }

birthday :: forall r. { age :: Int | r } -> { age :: Int | r }
birthday x = x { age = x.age + 1 }

promote :: User -> User
promote = rename "boss" >>> birthday
