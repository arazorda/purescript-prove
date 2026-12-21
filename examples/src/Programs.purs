-- | Effects, and code written in JavaScript.
module Programs where

import Prelude

import Effect (Effect)
import Effect.Console (log)

foreign import checksum :: String -> Int

twice :: forall a. Effect a -> Effect a
twice action = do
  _ <- action
  action

announce :: String -> Effect Int
announce message = do
  log message
  let sum = checksum message
  log (show sum)
  pure sum

announceTwice :: String -> Effect Int
announceTwice message = announce message *> announce message

safeChecksum :: String -> Int
safeChecksum s = if checksum s < 0 then 0 else checksum s
