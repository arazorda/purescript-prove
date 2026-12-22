-- | Finds the checks of concurrent programs and state machines, and has them run in
-- | every order or every state.
module PursProve.Explore
  ( Check
  , Limits
  , Verdict(..)
  , checksIn
  , explore
  , usesChecks
  ) where

import Prelude

import Data.Argonaut.Core (stringify)
import Data.Argonaut.Decode (decodeJson, parseJson, printJsonDecodeError)
import Data.Argonaut.Encode (encodeJson)
import Data.Array (concatMap, elem, find, mapMaybe, zipWith)
import Data.Either (Either(..))
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Node.Path as Path
import PursProve.CoreFn (Module, QName(..), noPos)
import PursProve.Docs (Docs, Ty(..))
import PursProve.Run (fail, packageRoot, run)
import PursProve.Translate (Loc)

-- | The kind is "orders" or "states", as explore/main.mjs takes it.
type Check = { loc :: Loc, kind :: String }

type Limits = { orders :: Int, states :: Int, samples :: Int, seed :: Int }

data Verdict
  -- | How much was tried.
  = Checked String
  -- | The same, when there was too much to try and nothing wrong in what was tried.
  | Sampled String
  -- | Why.
  | Failed String

usesChecks :: Module -> Boolean
usesChecks m = elem "Proof.Concurrent" m.imports || elem "Proof.Machine" m.imports

-- | Every check in a module.
checksIn :: { core :: Module, docs :: Docs } -> Array Check
checksIn { core, docs } = Map.toUnfoldable docs.values # mapMaybe \(Tuple name type_) ->
  { kind: _, loc: { path: core.path, pos: posOf name, name: QName core.name name } } <$> kindOf type_
  where
  kindOf = case _ of
    TCon (QName "Proof.Concurrent" "EveryOrder") -> Just "orders"
    TCon (QName "Proof.Machine" "EveryState") -> Just "states"
    _ -> Nothing
  posOf name = maybe noPos _.pos (find (\b -> b.name == name) (concatMap _.binds core.groups))

explore :: String -> Limits -> Array Check -> Aff (Array { loc :: Loc, verdict :: Verdict })
explore output { orders, states, samples, seed } checks = do
  root <- liftEffect packageRoot
  result <- run "node" [ Path.concat [ root, "explore", "main.mjs" ], stringify (encodeJson { output, samples, seed, checks: map request checks }) ]
  case decodeJson =<< parseJson result.stdout of
    Right results -> pure (zipWith (\{ loc } r -> { loc, verdict: verdict r }) checks results)
    Left e -> fail ("The checks didn't run\n" <> result.stderr <> printJsonDecodeError e)
  where
  request { kind, loc: { name: QName module_ name } } = { module: module_, name, kind, limit: if kind == "orders" then orders else states }

  verdict :: { verdict :: String, text :: String } -> Verdict
  verdict { verdict: v, text } = case v of
    "checked" -> Checked text
    "sampled" -> Sampled text
    _ -> Failed text
