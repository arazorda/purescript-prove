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

theorem js.mod_toInt_all (x y : JSInt) :
    (Data.EuclideanRing.intMod x y).toInt = if y.toInt = 0 then 0 else x.toInt % y.toInt := by
  split
  · next h => simp [Data.EuclideanRing.intMod, h]
  · next h => exact js.mod_toInt x y h

private theorem js.bmod_eq_of_emod_eq {a b : Int} {m : Nat} (h : a % m = b % m) :
    a.bmod m = b.bmod m := by
  simp only [Int.bmod, h]

theorem js.bmod_id {a : Int} (lo : -2147483648 ≤ a) (hi : a ≤ 2147483647) :
    a.bmod 4294967296 = a :=
  Int.bmod_eq_of_le (by omega) (by omega)

theorem js.add_toInt (x y : JSInt) :
    (x + y).toInt = (x.toInt + y.toInt).bmod 4294967296 := by
  simp only [JSInt.add, JSInt.int_word, Int32.toInt_add, JSInt.bits_int]
  apply js.bmod_eq_of_emod_eq
  rw [Int.add_emod, Int.bmod_emod, Int.bmod_emod, ← Int.add_emod]

theorem js.sub_toInt (x y : JSInt) :
    (x - y).toInt = (x.toInt - y.toInt).bmod 4294967296 := by
  simp only [JSInt.sub, JSInt.int_word, Int32.toInt_sub, JSInt.bits_int]
  apply js.bmod_eq_of_emod_eq
  rw [Int.sub_emod, Int.bmod_emod, Int.bmod_emod, ← Int.sub_emod]

theorem js.neg_toInt (x : JSInt) :
    (-x).toInt = (-x.toInt).bmod 4294967296 := by
  simp only [JSInt.neg, JSInt.int_word, Int32.toInt_neg, JSInt.bits_int]
  apply js.bmod_eq_of_emod_eq
  rw [← Int.zero_sub, Int.sub_emod, Int.bmod_emod, ← Int.sub_emod, Int.zero_sub]

theorem js.mul_toInt (x y : JSInt)
    (lo : -9007199254740992 ≤ x.toInt * y.toInt)
    (hi : x.toInt * y.toInt ≤ 9007199254740992) :
    (Data.Semiring.intMul x y).toInt = (x.toInt * y.toInt).bmod 4294967296 := by
  have h : -9007199254740992 ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ 9007199254740992 := ⟨lo, hi⟩
  simp only [Data.Semiring.intMul, h, and_self, ite_true, JSInt.int_word, Int32.toInt_mul, JSInt.bits_int]
  apply js.bmod_eq_of_emod_eq
  rw [Int.mul_emod, Int.bmod_emod, Int.bmod_emod, ← Int.mul_emod]

theorem js.mul_eq_word (x y : JSInt) (w : Int32) :
    Data.Semiring.intMul x y = JSInt.word w ↔ (Data.Semiring.intMul x y).toInt = w.toInt := by
  simp only [Data.Semiring.intMul, JSInt.word.injEq, JSInt.int_word, Int32.toInt_inj]

theorem js.word_eq_mul (w : Int32) (x y : JSInt) :
    JSInt.word w = Data.Semiring.intMul x y ↔ w.toInt = (Data.Semiring.intMul x y).toInt := by
  simp only [Data.Semiring.intMul, JSInt.word.injEq, JSInt.int_word, Int32.toInt_inj]

theorem js.mul_eq_mul (x y u v : JSInt) :
    Data.Semiring.intMul x y = Data.Semiring.intMul u v ↔
      (Data.Semiring.intMul x y).toInt = (Data.Semiring.intMul u v).toInt := by
  simp only [Data.Semiring.intMul, JSInt.word.injEq, JSInt.int_word, Int32.toInt_inj]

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
