-- | A search box that asks a server on every key press. Answers can come back in
-- | another order than the questions.
module Suggestions where

import Prelude

import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Effect.Ref (Ref)
import Effect.Ref as Ref

type Box =
  { asked :: Ref Int
  , shown :: Ref String
  }

newBox :: Aff Box
newBox = liftEffect ({ asked: _, shown: _ } <$> Ref.new 0 <*> Ref.new "")

-- | Shows the answer, unless something else was typed since.
search :: (String -> Aff String) -> Box -> String -> Aff Unit
search ask box text = do
  number <- liftEffect (Ref.modify (_ + 1) box.asked)
  answer <- ask text
  latest <- liftEffect (Ref.read box.asked)
  when (number == latest) (liftEffect (Ref.write answer box.shown))
