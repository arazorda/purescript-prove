module Order.Proofs where

import Order (Order, idleMeansUncharged, refund)
import Proof (Theorem, holds, qed, theorem, (==>))

refundKeepsRule :: Order -> Theorem
refundKeepsRule o = theorem (holds (idleMeansUncharged o) ==> holds (idleMeansUncharged (refund o))) qed
