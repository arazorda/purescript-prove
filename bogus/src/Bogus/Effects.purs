module Bogus.Effects where

import Prelude

import Effect (Effect)
import Effect.Console (log)
import Proof (Theorem, qed, theorem, (===))

orderIgnored :: Theorem
orderIgnored = theorem ((log "a" *> log "b") === (log "b" *> log "a")) qed

repeatIgnored :: forall a. Effect a -> Theorem
repeatIgnored action = theorem ((action *> action) === action) qed

nothingHappens :: Theorem
nothingHappens = theorem (log "a" === pure unit) qed
