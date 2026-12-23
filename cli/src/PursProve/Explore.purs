-- | Finds the checks of concurrent programs and state machines, and has them run in
-- | every order or every state.
module PursProve.Explore
  ( Check
  , Limits
  , Settings
  , Outcome
  , Kind(..)
  , kindName
  , Verdict(..)
  , checksIn
  , explore
  , validate
  , Response
  , Request
  ) where

import Prelude

import Data.Argonaut.Core (stringify)
import Data.Argonaut.Decode (decodeJson, parseJson, printJsonDecodeError)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (concatMap, find, length, mapMaybe, zip)
import Data.Either (Either(..), either)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Traversable (for)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import PursProve.Env (Env, normalType)
import PursProve.CoreFn (Module, QName(..), noPos)
import PursProve.Docs (Docs, Ty(..))
import PursProve.Run (cliFolder, fail, runInput, newId)
import PursProve.Translate (Loc)

-- | The kind is "orders" or "states", as explore/main.js takes it.
type Check = { loc :: Loc, kind :: Kind }

data Kind = Orders | States

derive instance Eq Kind

kindName :: Kind -> String
kindName Orders = "orders"
kindName States = "states"

type Settings = { jobs :: Int, timeout :: Int, skip :: Boolean, replay :: Maybe String }
type Outcome = { loc :: Loc, kind :: Kind, verdict :: Verdict, reason :: String, replay :: Maybe String, discovered :: Int, expanded :: Int }

type Limits = { orders :: Int, states :: Int, samples :: Int, seed :: Int }

data Verdict
  -- | How much was tried.
  = Checked String
  -- | The same, when there was too much to try and nothing wrong in what was tried.
  | Sampled String
  -- | Why.
  | Failed String

-- | Every check in a module.
checksIn :: Env -> { core :: Module, docs :: Docs } -> Array Check
checksIn env { core, docs } = Map.toUnfoldable docs.values # mapMaybe \(Tuple name type_) ->
  { kind: _, loc: { path: core.path, pos: posOf name, name: QName core.name name } } <$> kindOf (normalType env type_)
  where
  kindOf = case _ of
    TCon (QName "Proof.Concurrent" "EveryOrder") -> Just Orders
    TCon (QName "Proof.Machine" "EveryState") -> Just States
    _ -> Nothing
  posOf name = maybe noPos _.pos (find (\b -> b.name == name) (concatMap _.binds core.groups))

-- | On what `purs` made, or on what `purs-backend-es` makes of that when told these arguments.
explore :: String -> Maybe (Array String) -> Settings -> Limits -> Array Check -> Aff (Array Outcome)
explore output backend settings limits@{ samples, seed } checks = do
  id <- liftEffect newId
  let requests = map (request limits) checks
  let input = stringify (encodeJson { id, output, backend, settings, samples, seed, checks: requests })
  result <- runInput settings.jobs "node" [ cliFolder <> "explore/main.js" ] input
  when (result.status /= 0) (fail ("The checks didn't run\n" <> result.stderr))
  case decodeJson =<< parseJson result.stdout of
    Left e -> fail ("The checks didn't run\n" <> result.stderr <> printJsonDecodeError e)
    Right results -> either fail pure (validate id limits checks results)

type Request = { module :: String, name :: String, kind :: String, limit :: Int }

request :: Limits -> Check -> Request
request { orders, states } { kind, loc: { name: QName module_ name } } =
  { module: module_, name, kind: kindName kind, limit: if kind == Orders then orders else states }

-- | No positional pairing until the complete batch has been accounted for.
validate :: String -> Limits -> Array Check -> Array Response -> Either String (Array Outcome)
validate id limits checks results = do
  unless (length checks == length results) (Left "Wrong number of check results")
  for (zip checks results) \(Tuple check r) -> do
    unless (r.id == id && r.check == request limits check) (Left "Mismatched check result")
    verdict <- case r.verdict of
      "checked" | r.reason == "checked" -> pure (Checked r.text)
      "sampled" | r.reason == "sampled" -> pure (Sampled r.text)
      "failed" -> pure (Failed r.text)
      _ -> Left ("Invalid verdict " <> r.verdict)
    pure { loc: check.loc, kind: check.kind, verdict, reason: r.reason, replay: r.replay, discovered: r.discovered, expanded: r.expanded }

type Response =
  { id :: String
  , check :: Request
  , verdict :: String
  , text :: String
  , reason :: String
  , replay :: Maybe String
  , discovered :: Int
  , expanded :: Int
  }
