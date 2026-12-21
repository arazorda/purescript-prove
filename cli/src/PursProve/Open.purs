-- | The compiler only describes what a module exports. To learn the types of the
-- | rest, the checker has it compile a copy of the module without its export list.
module PursProve.Open (openCopy) where

import Prelude

import Data.Array (all, elem, length, slice, (!!))
import Data.Array as Array
import Data.Foldable (sum)
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.String.CodeUnits (fromCharArray, toCharArray)
import PursProve.Docs (openPrefix)

-- | The source of the copy, with everything else on the line it was. Nothing if
-- | the module already exports everything.
openCopy :: String -> Maybe String
openCopy source = do
  let keyword = blank 0
  if at keyword (keyword + 6) == "module" then pure unit else Nothing
  let name = blank (keyword + 6)
  let nameEnd = until (\c -> elem c [ ' ', '\n', '\r', '\t', '(', '{' ]) name
  let list = blank nameEnd
  if chars !! list == Just '(' then pure unit else Nothing
  end <- close 0 list
  pure (at 0 name <> openPrefix <> at name nameEnd <> newlines list end <> " " <> at end (length chars))
  where
  chars = toCharArray source
  at from to = fromCharArray (slice from to chars)
  newlines from to = fromCharArray (Array.replicate (sum (map (\c -> if c == '\n' then 1 else 0) (slice from to chars))) '\n')

  until stop i = case chars !! i of
    Just c | not (stop c) -> until stop (i + 1)
    _ -> i

  -- Skips spaces and comments.
  blank i = case comment i of
    Just end -> blank end
    Nothing | maybe false (flip elem [ ' ', '\n', '\r', '\t' ]) (chars !! i) -> blank (i + 1)
    Nothing -> i

  comment i
    | at i (i + 2) == "{-" = Just (blockEnd (i + 2))
    | at i (i + 2) == "--" =
        let
          -- `-->` is an operator.
          end = until (not <<< flip elem symbols) i
        in
          if all (_ == '-') (slice i end chars) then Just (until (_ == '\n') end) else Nothing
    | otherwise = Nothing

  blockEnd i
    | i >= length chars || at i (i + 2) == "-}" = i + 2
    | otherwise = blockEnd (i + 1)

  symbols = toCharArray ":!#$%&*+./<=>?@\\^|-~"

  -- Where the parenthesis that opens at `i` is closed.
  close depth i = case fromMaybe i (comment i) of
    j | j /= i -> close depth j
    _ -> case chars !! i of
      Nothing -> Nothing
      Just '(' -> close (depth + 1) (i + 1)
      Just ')' | depth == 1 -> Just (i + 1)
      Just ')' -> close (depth - 1) (i + 1)
      -- Skips an operator as a whole, so that `<--` doesn't start a comment.
      Just c | elem c symbols -> close depth (until (not <<< flip elem symbols) i)
      Just _ -> close depth (i + 1)
