module Order where

data Status = Idle | Charging | Paid
data Charges = None | Once

type Order = { status :: Status, charges :: Charges }

refund :: Order -> Order
refund o = case o.status of
  Paid -> o { status = Idle, charges = None }
  _ -> o

idleMeansUncharged :: Order -> Boolean
idleMeansUncharged o = case o.status, o.charges of
  Idle, Once -> false
  _, _ -> true
