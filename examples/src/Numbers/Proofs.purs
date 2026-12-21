module Numbers.Proofs where

import Prelude

import Numbers (Order, clamp', discount)
import Proof (Theorem, holds, qed, theorem, (===))

rounding :: Boolean
rounding =
  0.1 + 0.2 /= 0.3
    && 0.1 + 0.2 == 0.30000000000000004
    && 1.0e308 * 10.0 == 1.0 / 0.0
    && 0.5 + 0.25 == 0.75
    && clamp' (-2.5) == 0.0

roundingHolds :: Theorem
roundingHolds = theorem (holds rounding) qed

discountKeepsQuantity :: Number -> Order -> Theorem
discountKeepsQuantity rate order = theorem ((discount rate order).quantity === order.quantity) qed
