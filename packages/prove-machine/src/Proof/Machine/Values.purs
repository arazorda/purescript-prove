-- | Every value of a type, or a few small ones if it has too many.
-- |
-- | The `Generic` fallback enumerates constructors eagerly, so calling `values` or
-- | `valuesFrom` on a recursive `Generic` type (such as `List` or a recursive tree)
-- | does not terminate. Define a custom `Values` instance or pass an explicit list
-- | of actions instead.
module Proof.Machine.Values
  ( Bounds
  , class GenericValues
  , class RecordValues
  , class Values
  , genericValuesFrom
  , recordValuesFrom
  , small
  , values
  , valuesFrom
  ) where

import Prelude

import Data.Array (concat, replicate, (..))
import Data.Generic.Rep (class Generic, Argument(..), Constructor(..), NoArguments(..), NoConstructors, Product(..), Sum(..), to)
import Data.Int (toNumber)
import Data.Symbol (class IsSymbol)
import Data.Traversable (sequence)
import Prim.Row (class Cons, class Lacks)
import Prim.RowList (class RowToList, Cons, Nil, RowList) as RL
import Record (insert)
import Type.Proxy (Proxy(..))

-- | What to use for types that have too many values. Arrays have at most `longest`
-- | elements.
type Bounds = { ints :: Array Int, strings :: Array String, chars :: Array Char, longest :: Int }

small :: Bounds
small = { ints: (-3) .. 3, strings: [ "", "a", "b" ], chars: [ 'a', 'b' ], longest: 2 }

-- | Every value of a type, with the numbers from -3 to 3, the strings "", "a" and "b",
-- | and arrays of at most two elements. Types of your own need a `Generic` instance.
-- |
-- | Does not terminate on recursive `Generic` types (such as `List` or recursive
-- | trees); give them a custom `Values` instance or an explicit action list instead.
values :: forall a. Values a => Array a
values = valuesFrom small

class Values a where
  -- | Like `values`, but with other numbers and strings, such as
  -- | `valuesFrom small { ints = [ 0, 100 ] }`.
  -- |
  -- | The `Generic` fallback instance does not terminate on recursive types (such as
  -- | `List` or recursive trees); define a custom `Values` instance or pass an
  -- | explicit action list instead.
  valuesFrom :: Bounds -> Array a

instance Values Int where
  valuesFrom = _.ints
else instance Values Number where
  valuesFrom = map toNumber <<< _.ints
else instance Values String where
  valuesFrom = _.strings
else instance Values Char where
  valuesFrom = _.chars
else instance Values Boolean where
  valuesFrom _ = [ false, true ]
else instance Values Ordering where
  valuesFrom _ = [ LT, EQ, GT ]
else instance Values Unit where
  valuesFrom _ = [ unit ]
else instance Values a => Values (Array a) where
  valuesFrom bounds = concat (map (\n -> sequence (replicate n (valuesFrom bounds))) (0 .. max 0 bounds.longest))
else instance (RL.RowToList row list, RecordValues list row) => Values (Record row) where
  valuesFrom = recordValuesFrom (Proxy :: Proxy list)
else instance (Generic a rep, GenericValues rep) => Values a where
  valuesFrom bounds = map to (genericValuesFrom bounds)

class RecordValues :: RL.RowList Type -> Row Type -> Constraint
class RecordValues list row | list -> row where
  recordValuesFrom :: Proxy list -> Bounds -> Array (Record row)

instance RecordValues RL.Nil () where
  recordValuesFrom _ _ = [ {} ]

instance (IsSymbol name, Values a, RecordValues rest others, Lacks name others, Cons name a others row) => RecordValues (RL.Cons name a rest) row where
  recordValuesFrom _ bounds = insert (Proxy :: Proxy name) <$> valuesFrom bounds <*> recordValuesFrom (Proxy :: Proxy rest) bounds

class GenericValues rep where
  genericValuesFrom :: Bounds -> Array rep

instance GenericValues NoConstructors where
  genericValuesFrom _ = []

instance (GenericValues a, GenericValues b) => GenericValues (Sum a b) where
  genericValuesFrom bounds = map Inl (genericValuesFrom bounds) <> map Inr (genericValuesFrom bounds)

instance (GenericValues a, GenericValues b) => GenericValues (Product a b) where
  genericValuesFrom bounds = Product <$> genericValuesFrom bounds <*> genericValuesFrom bounds

instance GenericValues a => GenericValues (Constructor name a) where
  genericValuesFrom bounds = map Constructor (genericValuesFrom bounds)

instance GenericValues NoArguments where
  genericValuesFrom _ = [ NoArguments ]

instance Values a => GenericValues (Argument a) where
  genericValuesFrom bounds = map Argument (valuesFrom bounds)
