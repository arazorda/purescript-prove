-- | What `Orders` works with, for checks.
module Orders.World where

import Prelude

import Data.Array (any, filter, length)
import Data.Either (Either(..))
import Effect.Aff (Aff, throwError)
import Effect.Exception (error)
import Orders (Order, Refused(..), Services, Status(..))
import Proof.Turso (Database, Table, Violation(..), batch, check, from, insert, newDatabase, references, table, unique, update, updateFrom)

type Item = { id :: Int, stock :: Int }

type World = { db :: Database, items :: Table Item, orders :: Table Order }

-- | With so many of the only item there is.
newWorld :: Int -> Aff World
newWorld stock = do
  db <- newDatabase
  items <- table db [ check "in_stock" \i -> i.stock >= 0, unique "items.id" _.id ] [ { id: 1, stock } ]
  orders <- table db [ references _.item items _.id, unique "orders.id" _.id ] []
  pure { db, items, orders }

servicesOf :: World -> Services
servicesOf { db, items, orders } =
  { order: \{ id, item } -> do
      result <- batch db ("orders for " <> id) ado
        _ <- insert orders { id, item, status: Awaiting }
        _ <- update items (\i -> i.id == item) \i -> i { stock = i.stock - 1 }
        in unit
      case result of
        Right _ -> pure (Right unit)
        Left (Unique "orders.id") -> pure (Left AlreadyOrdered)
        Left (Check "in_stock") -> pure (Left NothingLeft)
        Left other -> throwError (error (show other))
  , reject: \id -> do
      let isWaiting o = o.id == id && o.status == Awaiting
      -- The status comes last, because the first one looks at it.
      result <- batch db ("rejects " <> id) ado
        _ <- updateFrom (filter isWaiting <$> from orders) items
          (\waiting i -> any (\o -> o.item == i.id) waiting)
          (\waiting i -> i { stock = i.stock + length (filter (\o -> o.item == i.id) waiting) })
        _ <- update orders isWaiting _ { status = Rejected }
        in unit
      case result of
        Right _ -> pure unit
        Left violation -> throwError (error (show violation))
  }
