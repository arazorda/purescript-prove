-- | Workers that take jobs from a queue. A worker that crashes loses its lease, and
-- | another one takes over.
module Jobs where

import Prelude

import Data.Array (all, findIndex, modifyAtIndices)
import Data.Generic.Rep (class Generic)
import Data.Maybe (maybe)
import Data.Show.Generic (genericShow)

data Job = Waiting | Leased Int | Done

derive instance Eq Job
derive instance Ord Job
derive instance Generic Job _
instance Show Job where
  show = genericShow

data Action = Take Int | Finish Int | Expire Int

derive instance Eq Action
derive instance Generic Action _
instance Show Action where
  show = genericShow

update :: Array Job -> Action -> Array Job
update jobs = case _ of
  Take worker | all (_ /= Leased worker) jobs -> change Waiting (Leased worker)
  Finish worker -> change (Leased worker) Done
  Expire worker -> change (Leased worker) Waiting
  _ -> jobs
  where
  change from to = findIndex (_ == from) jobs # maybe jobs \i -> modifyAtIndices [ i ] (const to) jobs
