module Test.Report (equal, fails, holds, report, say, setting, test) where

import Prelude

import Data.Either (Either(..))
import Data.Int as Int
import Data.Maybe (fromMaybe)
import Effect (Effect)
import Effect.Aff (Aff, runAff_, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error, message)
import Node.Encoding (Encoding(..))
import Node.Process as Process
import Node.Stream (writeString)

-- | The process only succeeds if this gets to its end.
report :: Aff Unit -> Effect Unit
report tests = do
  Process.setExitCode 1
  tests # runAff_ case _ of
    Right _ -> Process.setExitCode 0
    Left e -> write ("✖ " <> message e <> "\n")

test :: String -> Aff Unit -> Aff Unit
test name body = body *> say ("✔ " <> name <> "\n")

-- | The explorer takes what goes to the console.
say :: String -> Aff Unit
say = liftEffect <<< write

write :: String -> Effect Unit
write text = void (writeString Process.stdout UTF8 text)

fails :: forall a. String -> Aff a
fails = throwError <<< error

holds :: String -> Boolean -> Aff Unit
holds about ok = unless ok (fails about)

equal :: forall a. Eq a => Show a => String -> a -> a -> Aff Unit
equal about expected actual = holds (about <> "\nexpected " <> show expected <> "\nbut got  " <> show actual) (expected == actual)

-- | A number from the environment, to try more or others: RUNS and SEED.
setting :: String -> Int -> Effect Int
setting name default = fromMaybe default <<< (Int.fromString =<< _) <$> Process.lookupEnv name
