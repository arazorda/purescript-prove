-- | Finds the checks of concurrent programs, and has them run in every order.
module PursProve.Explore
  ( Explored
  , checksIn
  , explore
  , usesChecks
  ) where

import Prelude

import Data.Argonaut.Core (stringify)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, parseJson, printJsonDecodeError)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (concatMap, elem, find, length, mapMaybe, mapWithIndex, take, zip)
import Data.Either (Either(..))
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.String (joinWith)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Exception (throw)
import Node.Path as Path
import PursProve.CoreFn (Module, QName(..), noPos)
import PursProve.Docs (Docs, Ty(..))
import PursProve.Run (packageRoot, run)
import PursProve.Translate (Loc)

type Explored =
  { checked :: Array { name :: QName, orders :: Int }
  , failures :: Array { loc :: Loc, message :: String }
  -- | Checks that looked at the time.
  , timed :: Array QName
  }

library :: String
library = "Proof.Concurrent"

usesChecks :: Module -> Boolean
usesChecks m = elem library m.imports

-- | Every check in a module.
checksIn :: { core :: Module, docs :: Docs } -> Array Loc
checksIn m = Map.toUnfoldable m.docs.values # mapMaybe \(Tuple name type_) ->
  if type_ == TCon (QName library "EveryOrder") then Just { path: m.core.path, pos: posOf name, name: QName m.core.name name }
  else Nothing
  where
  posOf name = maybe noPos _.pos (find (\b -> b.name == name) (concatMap _.binds m.core.groups))

type Result =
  { kind :: String
  , orders :: Maybe Int
  , readsClock :: Maybe Boolean
  , message :: Maybe String
  , name :: Maybe String
  , steps :: Maybe Int
  , story :: Maybe (Array { step :: Maybe String, text :: Maybe String })
  }

explore :: { output :: String, limit :: Int } -> Array Loc -> Effect Explored
explore { output, limit } checks = do
  root <- packageRoot
  result <- run "node" [ Path.concat [ root, "explore", "main.mjs" ], stringify (encodeJson { output, limit, checks: map (\{ name: QName module_ name } -> { module: module_, name }) checks }) ]
  case decode result.stdout of
    Right results | length results == length checks -> pure (summary (zip checks results))
    Right _ -> throw "Some checks have no result. This is a bug in purs-prove"
    Left e -> throw ("The checks didn't run\n" <> result.stdout <> result.stderr <> printJsonDecodeError e)
  where
  decode :: String -> Either JsonDecodeError (Array Result)
  decode text = decodeJson =<< parseJson text

summary :: Array (Tuple Loc Result) -> Explored
summary results =
  { checked: results # mapMaybe \(Tuple loc r) -> if passed r then Just { name: loc.name, orders: fromMaybe 0 r.orders } else Nothing
  , failures: results # mapMaybe \(Tuple loc r) -> if passed r then Nothing else Just { loc, message: explain r }
  , timed: results # mapMaybe \(Tuple loc r) -> if r.readsClock == Just true then Just loc.name else Nothing
  }
  where
  passed r = r.kind == "true"

explain :: Result -> String
explain r = case r.kind of
  "false" -> "false" <> story
  "failed" -> "fails with \"" <> message <> "\"" <> story
  "uncaught" -> "nothing catches \"" <> message <> "\"" <> story
  "condition" -> "\"" <> fromMaybe "" r.name <> "\" doesn't hold" <> story
  "stuck" -> "never ends, as nothing is left that could wake it up" <> story
  "endless" -> "still going after " <> maybe "many" show r.steps <> " steps"
  "outside" -> "waits for something outside the program, which can't be put in every order. Replace it with steps made by `anyTime`" <> story
  "unrepeatable" -> "does something else when it runs again in the same order, so its orders can't be tried. It may keep something from the run before, such as a `Ref` outside the check"
  "unfinished" -> "not finished: it holds in the first " <> maybe "" show r.orders <> " orders, but there are more. Make it smaller, or raise `--orders`"
  "hangs" -> "one of its steps doesn't end"
  _ -> "didn't run: " <> message
  where
  message = fromMaybe "" r.message
  story = case fromMaybe [] r.story of
    [] -> ", before anything has happened"
    lines -> " in this order:\n" <> joinWith "\n" (numbered lines)

  numbered lines = lines # mapWithIndex \i line -> case line.step of
    Just step -> "  " <> show (length (mapMaybe _.step (take (i + 1) lines))) <> ". " <> step
    Nothing -> "     logs " <> show (fromMaybe "" line.text)
