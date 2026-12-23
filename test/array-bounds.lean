-- Appended to the Lean model by test/models.js. These examples must
-- finish without allocating or traversing the arrays they describe.
open «PS-»

example :
    (Data.Array.length (Data.Array.replicate (Data.EuclideanRing.intDiv (-2147483648) (-1)) true ++
      Data.Array.replicate 2147483647 true)).toInt = 4294967295 := by
  ps_close

example :
    Data.Array.index (Data.Array.replicate (JSInt.ofSize 4294967295) true) (JSInt.ofSize 4294967294) =
      Data.Maybe.Maybe.Just true := by
  ps_close
