module Bogus.Records where

import Prelude
import Proof (Theorem, qed, theorem, (===))

type Named r = { name :: String | r }

rename :: forall r. String -> Named r -> Named r
rename name x = x { name = name }

lastOneWins :: forall r. String -> String -> Named r -> Theorem
lastOneWins a b x = theorem (rename a (rename b x) === rename b x) qed

-- | The rest of the records may differ.
onlyNames :: forall r. String -> Named r -> Named r -> Theorem
onlyNames name x y = theorem (rename name x === rename name y) qed

sameName :: { name :: String, age :: Int } -> { name :: String, age :: Int } -> Theorem
sameName x y = theorem ((x.name == y.name) === (x == y)) qed
