-- | Every value of a type, or a few small ones if it has too many.
-- |
-- | A recursive `Generic` type, such as a list or a tree, has values without end. `Bounds.depth`
-- | says how often it may come up again inside of itself. Other types have all of their values,
-- | however deep they are.
module Proof.Machine.Values
  ( Bounds
  , ECons
  , ENil
  , class GenericValues
  , class GetEnv
  , class Member
  , class RecordValues
  , class Values
  , class ValuesFresh
  , class ValuesIn
  , class ValuesInMatch
  , genericValuesFrom
  , getEnv
  , recordValuesFrom
  , small
  , values
  , valuesFresh
  , valuesFrom
  , valuesIn
  , valuesInMatch
  ) where

import Prelude

import Data.Array (concat, replicate, (..))
import Data.Either (Either(..))
import Data.Generic.Rep (class Generic, Argument(..), Constructor(..), NoArguments(..), NoConstructors, Product(..), Sum(..), to)
import Data.Int (toNumber)
import Data.Maybe (Maybe(..))
import Data.Symbol (class IsSymbol)
import Data.Traversable (sequence)
import Prim.Boolean (False, True)
import Prim.Row (class Cons, class Lacks)
import Prim.RowList (class RowToList, Cons, Nil, RowList) as RL
import Record (insert)
import Type.Proxy (Proxy(..))

-- | What to use for types that have too many values. Arrays have at most `longest`
-- | elements, and a recursive type is inside of itself at most `depth` times.
type Bounds = { ints :: Array Int, strings :: Array String, chars :: Array Char, longest :: Int, depth :: Int }

small :: Bounds
small = { ints: (-3) .. 3, strings: [ "", "a", "b" ], chars: [ 'a', 'b' ], longest: 2, depth: 2 }

-- | Every value of a type, with the numbers from -3 to 3, the strings "", "a" and "b",
-- | arrays of at most two elements, and recursive types up to depth 2. Types of your
-- | own need a `Generic` instance.
values :: forall a. Values a => Array a
values = valuesFrom small

class ValuesIn ENil a <= Values a where
  -- | Like `values`, but with other bounds, such as
  -- | `valuesFrom small { ints = [ 0, 100 ] }` or `valuesFrom small { depth = 3 }`.
  valuesFrom :: Bounds -> Array a

instance ValuesIn ENil a => Values a where
  valuesFrom = valuesIn ENil

-- | Tracks types currently being expanded via `Generic` so recursive and mutually
-- | recursive `Generic` types tie the knot at compile time and stop at `depth < 0`. Only coming
-- | back to one of these takes from the `depth`.
data ENil = ENil

data ECons a rest = ECons (Bounds -> Array a) rest

class Member :: Type -> Type -> Boolean -> Constraint
class Member env a found | env a -> found

instance Member ENil a False
else instance Member (ECons a rest) a True
else instance Member rest a found => Member (ECons b rest) a found

class GetEnv env a where
  getEnv :: env -> Bounds -> Array a

instance GetEnv (ECons a rest) a where
  getEnv (ECons f _) = f
else instance GetEnv rest a => GetEnv (ECons b rest) a where
  getEnv (ECons _ rest) = getEnv rest

class ValuesIn env a where
  valuesIn :: env -> Bounds -> Array a

instance (Member env a found, ValuesInMatch found env a) => ValuesIn env a where
  valuesIn = valuesInMatch (Proxy :: Proxy found)

class ValuesInMatch :: Boolean -> Type -> Type -> Constraint
class ValuesInMatch found env a where
  valuesInMatch :: Proxy found -> env -> Bounds -> Array a

instance GetEnv env a => ValuesInMatch True env a where
  valuesInMatch _ env bounds = getEnv env bounds { depth = bounds.depth - 1 }

instance ValuesFresh env a => ValuesInMatch False env a where
  valuesInMatch _ = valuesFresh

class ValuesFresh env a where
  valuesFresh :: env -> Bounds -> Array a

instance ValuesFresh env Int where
  valuesFresh _ = _.ints
else instance ValuesFresh env Number where
  valuesFresh _ = map toNumber <<< _.ints
else instance ValuesFresh env String where
  valuesFresh _ = _.strings
else instance ValuesFresh env Char where
  valuesFresh _ = _.chars
else instance ValuesFresh env Boolean where
  valuesFresh _ _ = [ false, true ]
else instance ValuesFresh env Ordering where
  valuesFresh _ _ = [ LT, EQ, GT ]
else instance ValuesFresh env Unit where
  valuesFresh _ _ = [ unit ]
else instance ValuesIn env a => ValuesFresh env (Maybe a) where
  valuesFresh env bounds = [ Nothing ] <> map Just (valuesIn env bounds)
else instance (ValuesIn env a, ValuesIn env b) => ValuesFresh env (Either a b) where
  valuesFresh env bounds = map Left (valuesIn env bounds) <> map Right (valuesIn env bounds)
else instance ValuesIn env a => ValuesFresh env (Array a) where
  valuesFresh env bounds
    | bounds.longest <= 0 = [ [] ]
    | otherwise =
        let
          xs = valuesIn env bounds
        in
          concat (map (\n -> sequence (replicate n xs)) (0 .. bounds.longest))
else instance (RL.RowToList row list, RecordValues env list row) => ValuesFresh env (Record row) where
  valuesFresh = recordValuesFrom (Proxy :: Proxy list)
else instance (Generic a rep, GenericValues (ECons a env) rep) => ValuesFresh env a where
  valuesFresh env = go
    where
    go bounds
      | bounds.depth < 0 = []
      | otherwise = map to (genericValuesFrom (ECons go env) bounds)

class RecordValues :: Type -> RL.RowList Type -> Row Type -> Constraint
class RecordValues env list row | list -> row where
  recordValuesFrom :: Proxy list -> env -> Bounds -> Array (Record row)

instance RecordValues env RL.Nil () where
  recordValuesFrom _ _ _ = [ {} ]

instance (IsSymbol name, ValuesIn env a, RecordValues env rest others, Lacks name others, Cons name a others row) => RecordValues env (RL.Cons name a rest) row where
  recordValuesFrom _ env bounds = insert (Proxy :: Proxy name) <$> valuesIn env bounds <*> recordValuesFrom (Proxy :: Proxy rest) env bounds

class GenericValues env rep where
  genericValuesFrom :: env -> Bounds -> Array rep

instance GenericValues env NoConstructors where
  genericValuesFrom _ _ = []

instance (GenericValues env a, GenericValues env b) => GenericValues env (Sum a b) where
  genericValuesFrom env bounds = map Inl (genericValuesFrom env bounds) <> map Inr (genericValuesFrom env bounds)

instance (GenericValues env a, GenericValues env b) => GenericValues env (Product a b) where
  genericValuesFrom env bounds = Product <$> genericValuesFrom env bounds <*> genericValuesFrom env bounds

instance GenericValues env a => GenericValues env (Constructor name a) where
  genericValuesFrom env bounds = map Constructor (genericValuesFrom env bounds)

instance GenericValues env NoArguments where
  genericValuesFrom _ _ = [ NoArguments ]

instance ValuesIn env a => GenericValues env (Argument a) where
  genericValuesFrom env bounds = map Argument (valuesIn env bounds)
