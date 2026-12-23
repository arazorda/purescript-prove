-- Taking the numeric value forgets the sign of zero.
@[simp, grind =] theorem js.div_toInt (x y : JSInt) :
    (Data.EuclideanRing.intDiv x y).toInt = x.toInt / y.toInt := by
  have hx := x.bounds
  have hy := y.bounds
  have h := Int.natAbs_ediv_le_natAbs x.toInt y.toInt
  unfold Data.EuclideanRing.intDiv
  split
  · next hz => rw [hz, Int.ediv_zero]; rfl
  · dsimp only
    split
    · next hz => exact hz.1.symm
    · exact JSInt.int_ofInt (by omega) (by omega)

@[simp, grind =] theorem js.div_one (x : JSInt) :
    Data.EuclideanRing.intDiv x (.word 1) = x := by
  cases x with
  | word n =>
    have := Int32.toInt_lt n
    have := Int32.le_toInt n
    simp [JSInt.ofInt]; omega
  | wide n h => simp [JSInt.ofInt, h]
  | negZero => decide +kernel

theorem js.mod_toInt (x y : JSInt) (h : y.toInt ≠ 0) :
    (Data.EuclideanRing.intMod x y).toInt = x.toInt % y.toInt := by
  have := y.bounds
  have a := Int.emod_nonneg x.toInt h
  have b := Int.emod_lt x.toInt h
  rw [Data.EuclideanRing.intMod, if_neg h]
  exact JSInt.int_ofInt (by omega) (by omega)

-- Check the embedding over the whole array domain without constructing a
-- list with billions of entries. The bound is JavaScript's maximum length.
section ArrayBounds
variable {A : Type} (xs : List A) (i : Nat)

theorem js.length_value (h : xs.length ≤ 4294967295) :
    (Data.Array.length xs).toInt = xs.length := by
  simp [Nat.mod_eq_of_lt (show xs.length < 4294967296 by omega)]

theorem js.index_value (h : i < 4294967295) :
    Data.Array.index xs (JSInt.ofSize i) = js.maybe xs[i]? := by
  simp [Nat.mod_eq_of_lt (show i < 4294967296 by omega)]
  intro; omega

theorem js.map_index_value (h : i < xs.length) (bound : xs.length ≤ 4294967295) :
    ((Data.FunctorWithIndex.mapWithIndexArray (fun index _ => index) xs)[i]'(by simpa)).toInt = i := by
  simp [Nat.mod_eq_of_lt (show i < 4294967296 by omega)]

-- init slices up to the signed result of length - 1. Negative offsets
-- are relative to the end, unlike the index passed to last.
theorem js.init_end_value (h : i < 4294967295) :
    let offset := ((JSInt.ofSize (i + 1)) - 1).toInt
    js.initEnd i = (if offset < 0 then (↑i + 1 + offset).toNat else offset.toNat) := by
  simp [js.initEnd, Nat.mod_eq_of_lt (show i < 4294967296 by omega),
    Int32.toInt_sub, Int.bmod]
  (repeat' split) <;> omega
end ArrayBounds
