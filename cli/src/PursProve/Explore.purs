-- | Finds the checks of concurrent programs and state machines, and has them run in
-- | every order or every state.
module PursProve.Explore
  ( Check
  , Explored
  , Kind
  , checksIn
  , explore
  , usesChecks
  ) where

import Prelude

import Data.Argonaut.Core (stringify)
import Data.Argonaut.Decode (JsonDecodeError, decodeJson, parseJson, printJsonDecodeError)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (catMaybes, concat, concatMap, elem, find, length, mapMaybe, mapWithIndex, null, take, zip)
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
  { checked :: Array { name :: QName, amount :: String }
  -- | Those with too much to try, and nothing wrong in what was tried.
  , sampled :: Array { name :: QName, amount :: String }
  , failures :: Array { loc :: Loc, message :: String }
  -- | Checks that looked at the time.
  , timed :: Array QName
  -- | Checks that left out states because of an `onlyWhile`.
  , limited :: Array QName
  }

data Kind = Orders | States

type Check = { loc :: Loc, kind :: Kind }

usesChecks :: Module -> Boolean
usesChecks m = elem "Proof.Concurrent" m.imports || elem "Proof.Machine" m.imports

-- | Every check in a module.
checksIn :: { core :: Module, docs :: Docs } -> Array Check
checksIn m = Map.toUnfoldable m.docs.values # mapMaybe \(Tuple name type_) ->
  kindOf type_ <#> \kind -> { kind, loc: { path: m.core.path, pos: posOf name, name: QName m.core.name name } }
  where
  kindOf type_
    | type_ == TCon (QName "Proof.Concurrent" "EveryOrder") = Just Orders
    | type_ == TCon (QName "Proof.Machine" "EveryState") = Just States
    | otherwise = Nothing
  posOf name = maybe noPos _.pos (find (\b -> b.name == name) (concatMap _.binds m.core.groups))

type Result =
  { kind :: String
  , orders :: Maybe Int
  , states :: Maybe Int
  , runs :: Maybe Int
  , limited :: Maybe Boolean
  , stops :: Maybe Boolean
  , readsClock :: Maybe Boolean
  , message :: Maybe String
  , name :: Maybe String
  , steps :: Maybe Int
  , story :: Maybe (Array Line)
  }

type Line = { step :: Maybe String, text :: Maybe String, state :: Maybe String, note :: Maybe String }

explore :: { output :: String, orders :: Int, states :: Int, samples :: Int, seed :: Int } -> Array Check -> Effect Explored
explore { output, orders, states, samples, seed } checks = do
  root <- packageRoot
  result <- run "node" [ Path.concat [ root, "explore", "main.mjs" ], stringify (encodeJson { output, samples, seed, checks: map request checks }) ]
  case decode result.stdout of
    Right results | length results == length checks -> pure (summary (zip checks results))
    Right _ -> throw "Some checks have no result. This is a bug in purs-prove"
    Left e -> throw ("The checks didn't run\n" <> result.stdout <> result.stderr <> printJsonDecodeError e)
  where
  decode :: String -> Either JsonDecodeError (Array Result)
  decode text = decodeJson =<< parseJson text

  request { kind, loc: { name: QName module_ name } } = case kind of
    Orders -> { module: module_, name, kind: "orders", limit: orders }
    States -> { module: module_, name, kind: "states", limit: states }

summary :: Array (Tuple Check Result) -> Explored
summary results =
  { checked: results # mapMaybe \(Tuple check r) -> if r.kind == "true" then Just { name: check.loc.name, amount: amount check.kind r } else Nothing
  , sampled: results # mapMaybe \(Tuple check r) -> if r.kind == "sampled" then Just { name: check.loc.name, amount: tried check.kind r } else Nothing
  , failures: results # mapMaybe \(Tuple { kind, loc } r) -> if passed r then Nothing else Just { loc, message: explain kind r }
  , timed: results # mapMaybe \(Tuple check r) -> if r.readsClock == Just true then Just check.loc.name else Nothing
  , limited: results # mapMaybe \(Tuple check r) -> if passed r && r.limited == Just true then Just check.loc.name else Nothing
  }
  where
  passed r = r.kind == "true" || r.kind == "sampled"

amount :: Kind -> Result -> String
amount kind r = case kind of
  Orders -> count r.orders " order"
  States -> count r.states " state"
  where
  count n what = maybe "many" show n <> what <> (if n == Just 1 then "" else "s")

tried :: Kind -> Result -> String
tried kind r = amount kind r <> " and " <> maybe "many" show r.runs <> " random runs"

explain :: Kind -> Result -> String
explain Orders r = case r.kind of
  "false" -> "false" <> story
  "failed" -> "fails with \"" <> message r <> "\"" <> story
  "uncaught" -> "nothing catches \"" <> message r <> "\"" <> story
  "condition" -> quoted r <> " doesn't hold" <> story
  "stuck" -> "never ends, as nothing is left that could wake it up" <> story
  "endless" -> "still going after " <> maybe "many" show r.steps <> " steps"
  "outside" -> "waits for something outside the program, which can't be put in every order. Replace it with steps made by `anyTime`" <> story
  "unrepeatable" -> "does something else when it runs again in the same order, so its orders can't be tried. It may keep something from the run before, such as a `Ref` outside the check"
  "unfinished" -> "not finished: it holds in the first " <> amount Orders r <> ", but there are more. Make it smaller, raise `--orders`, or try some of the others with `--samples`"
  "hangs" -> "one of its steps doesn't end"
  _ -> "didn't run: " <> message r
  where
  story = case fromMaybe [] r.story of
    [] -> ", before anything has happened"
    lines -> " in this order:\n" <> numbered lines
explain States r = case r.kind of
  "always" -> quoted r <> " doesn't hold" <> after
  "eachStep" -> quoted r <> " doesn't hold for the last of these steps:\n" <> story
  "follows" -> "doesn't follow " <> quoted r <> after
  "stopsOnlyWhen" -> "no action is possible any more, but " <> quoted r <> " doesn't hold" <> after
  "canReach" -> quoted r <> " is true in none of the " <> amount States r
  "unseen" -> quoted r <> " hasn't been true in " <> tried States r <> ", but there are more states"
  "eventually" -> quoted r <> " may never become true" <> forever
  "leadsTo" -> quoted r <> " may not become true any more" <> forever
  "settles" -> quoted r <> " may never stay true" <> forever
  "failed" -> "fails with \"" <> message r <> "\"" <> after
  "unfinished" -> "not finished: nothing is wrong with the first " <> amount States r <> ", but there are more. Give it fewer actions, limit it with `onlyWhile`, raise `--states`, or try some of the others with `--samples`"
  "hangs" -> "one of its steps doesn't end, or it has far too many actions"
  _ -> "didn't run: " <> message r
  where
  lines = fromMaybe [] r.story
  story = numbered lines
  after = (if null (mapMaybe _.step lines) then " at the start:\n" else " after these steps:\n") <> story
  forever = (if r.stops == Just true then ", because it can stop here:\n" else ", because this can go on forever:\n") <> story

message :: Result -> String
message r = fromMaybe "" r.message

quoted :: Result -> String
quoted r = "\"" <> fromMaybe "" r.name <> "\""

numbered :: Array Line -> String
numbered lines = joinWith "\n" $ concat $ lines # mapWithIndex \i line -> catMaybes
  [ line.step <#> \step -> "  " <> show (length (mapMaybe _.step (take (i + 1) lines))) <> ". " <> step
  , line.state <#> \state -> "     " <> state
  , line.text <#> \text -> "     logs " <> show text
  , line.note <#> \note -> "  " <> note
  ]
