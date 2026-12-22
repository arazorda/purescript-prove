-- | Two programs write the same thing, and either can be the last. So none of these holds, and
-- | they are found only if nothing hides that both touch it. `purs-backend-es` puts what does
-- | the writing where it is used.
module Bogus.LastRow where

import Prelude

import Control.Monad.ST.Global (Global, toEffect)
import Control.Monad.ST.Internal (STRef)
import Control.Monad.ST.Internal as STRef
import Control.Parallel (parTraverse_)
import Data.Array (last)
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Aff.AVar as AVar
import Effect.Class (liftEffect)
import Effect.Ref as Ref
import Proof.Concurrent (EveryOrder, anyTime, everyOrder)
import Proof.Database (Isolation(..), newDatabase, rows, table, transaction, update)

type Place = { write :: String -> Aff Unit, read :: Aff String }

lastIsNot :: String -> Aff Place -> EveryOrder
lastIsNot name newPlace = everyOrder do
  place <- newPlace
  parTraverse_ place.write [ "a", "b" ]
  final <- place.read
  pure (final /= name)

-- | Has more to do after that. The end of a fiber matters to whoever waits for it, so a write in
-- | the same step would never be left out.
soon :: (String -> Aff Unit) -> String -> Aff Unit
soon write name = anyTime ("writing " <> name) *> write name *> anyTime "going on"

inRow :: Aff Place
inRow = do
  db <- newDatabase
  t <- table db "t" _.id [] [ { id: 1, by: "" } ]
  pure
    { write: \by -> transaction db ReadCommitted \tx -> void (update tx t (const true) _ { by = by })
    , read: liftEffect (rows t) <#> case _ of
        [ { by } ] -> by
        _ -> ""
    }

rowNeverA :: EveryOrder
rowNeverA = lastIsNot "a" inRow

rowNeverB :: EveryOrder
rowNeverB = lastIsNot "b" inRow

inRef :: Aff Place
inRef = do
  ref <- liftEffect (Ref.new "")
  pure { write: soon (liftEffect <<< flip Ref.write ref), read: liftEffect (Ref.read ref) }

refNeverA :: EveryOrder
refNeverA = lastIsNot "a" inRef

refNeverB :: EveryOrder
refNeverB = lastIsNot "b" inRef

-- | Becomes a variable, because nothing but these two sees the `Ref`.
inVariable :: Aff Place
inVariable = liftEffect do
  ref <- Ref.new ""
  pure { write: soon (\name -> liftEffect (Ref.modify_ (const name) ref)), read: liftEffect (Ref.read ref) }

variableNeverA :: EveryOrder
variableNeverA = lastIsNot "a" inVariable

variableNeverB :: EveryOrder
variableNeverB = lastIsNot "b" inVariable

inAVar :: Aff Place
inAVar = do
  var <- AVar.new ""
  pure { write: soon (\name -> AVar.take var *> AVar.put name var), read: AVar.read var }

avarNeverA :: EveryOrder
avarNeverA = lastIsNot "a" inAVar

avarNeverB :: EveryOrder
avarNeverB = lastIsNot "b" inAVar

inSTRef :: Aff Place
inSTRef = do
  ref <- liftEffect (toEffect (STRef.new "") :: Effect (STRef Global String))
  pure { write: soon (\name -> liftEffect (void (toEffect (STRef.write name ref)))), read: liftEffect (toEffect (STRef.read ref)) }

stRefNeverA :: EveryOrder
stRefNeverA = lastIsNot "a" inSTRef

stRefNeverB :: EveryOrder
stRefNeverB = lastIsNot "b" inSTRef

inSTArray :: Aff Place
inSTArray = do
  names <- liftEffect (toEffect STArray.new :: Effect (STArray Global String))
  pure
    { write: soon (\name -> liftEffect (void (toEffect (STArray.push name names))))
    , read: liftEffect (toEffect (STArray.freeze names)) <#> last >>> case _ of
        Just name -> name
        Nothing -> ""
    }

stArrayNeverA :: EveryOrder
stArrayNeverA = lastIsNot "a" inSTArray

stArrayNeverB :: EveryOrder
stArrayNeverB = lastIsNot "b" inSTArray
