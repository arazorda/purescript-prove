module Proof (Law, Reason, Theorem, theorem, equals, (===), holds, implies, (==>), qed, by, claim) where

data Law = Law
data Reason = Reason
data Theorem = Theorem

-- | Both sides are always equal.
equals :: forall a. a -> a -> Law
equals _ _ = Law

infix 4 equals as ===

holds :: Boolean -> Law
holds _ = Law

implies :: Law -> Law -> Law
implies _ _ = Law

infixr 2 implies as ==>

-- | Follows by evaluating the definitions.
qed :: Reason
qed = Reason

-- | Follows from these theorems (a recursive call is the induction hypothesis).
by :: Array Theorem -> Reason
by _ = Reason

-- | Proves an intermediate law, then uses it in the rest of the proof.
claim :: Law -> Reason -> Reason -> Reason
claim _ _ _ = Reason

theorem :: Law -> Reason -> Theorem
theorem _ _ = Theorem
