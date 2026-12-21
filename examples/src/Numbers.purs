-- | `Number` is what JavaScript calls a number.
module Numbers where

import Prelude

type Order = { price :: Number, quantity :: Int, note :: String }

discount :: Number -> Order -> Order
discount rate order = order { price = order.price * (1.0 - rate) }

clamp' :: Number -> Number
clamp' x = if x < 0.0 then 0.0 else x
