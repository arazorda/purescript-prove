-- | Functions over open records work for any record that has their fields.
module Records where

import Prelude

type Named r = { name :: String | r }

rename :: forall r. String -> Named r -> Named r
rename name x = x { name = name }

nameOf :: forall r. { name :: String | r } -> String
nameOf = _.name

type User = { name :: String, age :: Int }

birthday :: forall r. { age :: Int | r } -> { age :: Int | r }
birthday x = x { age = x.age + 1 }

promote :: User -> User
promote = rename "boss" >>> birthday

type Special = { "a, b" :: Int, "a»b" :: Int, "a«b" :: Int, "a\nb" :: Int, "a}b" :: Int, "" :: Int }

bumpSpecial :: Special -> Special
bumpSpecial r = r { "a, b" = r."a, b" + 1, "a»b" = r."a»b" + 1, "a\nb" = r."a\nb" + 1 }
