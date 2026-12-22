-- | Runs all tests.
module Test.Main where

import Prelude

import Control.Parallel (parTraverse)
import Data.Array (all)
import Effect (Effect)
import Effect.Aff (Aff)
import Test.Process (Result, exploring, models, plain)
import Test.Report (holds, report, say)

main :: Effect Unit
main = report do
  ends <- parTraverse shows
    [ plain "Test.Compiler"
    , plain "Test.Cli"
    , plain "Test.Database"
    , plain "Test.Turso"
    , exploring "Test.Queue"
    , plain "Test.Backend"
    , models
    , exploring "Test.Skipping"
    , exploring "Test.Orders"
    , plain "Test.States"
    ]
  holds "Some tests failed" (all (_ == 0) ends)

shows :: Aff Result -> Aff Int
shows run = do
  { status, stdout, stderr } <- run
  status <$ say (stdout <> stderr)
