import ColadaEngine.Percolator.I128Limbs

/-!
# The deployed limbs and the Kani newtypes compute exactly what `I128.lean` says

For every method of `I128` / `U128` in `percolator/src/i128.rs`:
* the deployed `[u64; 2]` version (`I128Bpf`, `U128Bpf`), read through `toInt` / `toNat`,
  returns the meaning of `I128.lean`;
* the Kani newtype version (`I128Kani`, `U128Kani`) returns the same meaning;
* hence the two `cfg` variants agree, and a property Kani proved on the newtype carries over
  to the deployed type for these methods.

No SAT-backed or compiler-trusting tactic is used: every proof is by core `BitVec` / `Int` /
`Nat` lemmas, `simp`, `omega` and kernel `decide` on closed constants, so every theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/
set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator
open Prim

/-! ## The two halves are a faithful store -/

/-- Splitting a signed amount into the two stored halves and reading it back gives the same
amount, for every `i128`: storing a balance never alters it. -/
theorem I128Bpf.get_new (v : BitVec 128) : (I128Bpf.new v).get = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [I128Bpf.new, I128Bpf.get, Prim.asU64, Prim.u64As128, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight]
  by_cases h : i < 64
  · simp [h]; intro; omega
  · have h1 : i - 64 < 64 := by omega
    have h2 : 64 + (i - 64) = i := by omega
    have h3 : i - 64 < 128 := by omega
    have h4 : ¬ 128 ≤ i - 64 := by omega
    simp [h, h1, h2, h3, h4, hi]

/-- Every pair of stored halves is the split of the amount it reads as: no two different
stored states hold the same balance. -/
theorem I128Bpf.new_get (x : I128Bpf) : I128Bpf.new x.get = x := by
  cases x with
  | mk lo hi =>
  simp only [I128Bpf.new, I128Bpf.get, Prim.asU64, Prim.u64As128, I128Bpf.mk.injEq]
  constructor
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i h
    simp [h]
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i h
    have h2 : 64 + i < 128 := by omega
    have h3 : ¬ 64 + i < 64 := by omega
    have h4 : 64 + i - 64 = i := by omega
    have h5 : i < 128 := by omega
    have h6 : ¬ 128 ≤ i := by omega
    simp only [UInt64.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, h, h2, h3, h4, h5, h6, decide_true,
      decide_false, Bool.true_and, Bool.not_false, Bool.false_and, Bool.and_false,
      Bool.or_false, ite_true, Bool.not_true]
    simp

/-- Storing an unsigned amount in two halves and reading it back gives the same amount. -/
theorem U128Bpf.get_new (v : BitVec 128) : (U128Bpf.new v).get = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [U128Bpf.new, U128Bpf.get, Prim.asU64, Prim.u64As128]
  by_cases h : i < 64
  · simp [h]; intro; omega
  · have h1 : i - 64 < 64 := by omega
    have h2 : 64 + (i - 64) = i := by omega
    simp [h, h1, h2, hi]; intro; omega

/-- Every stored unsigned pair is the split of the amount it reads as. -/
theorem U128Bpf.new_get (x : U128Bpf) : U128Bpf.new x.get = x := by
  cases x with
  | mk lo hi =>
  simp only [U128Bpf.new, U128Bpf.get, Prim.asU64, Prim.u64As128, U128Bpf.mk.injEq]
  constructor
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i h
    simp [h]
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i h
    have h2 : 64 + i < 128 := by omega
    have h3 : ¬ 64 + i < 64 := by omega
    have h4 : 64 + i - 64 = i := by omega
    have h5 : i < 128 := by omega
    simp [h, h2, h3, h4, h5]

/-- Two stored signed values are equal exactly when they hold the same amount, so the derived
field-by-field `PartialEq` agrees with `Ord`. -/
theorem I128Bpf.eq_iff_toInt_eq {x y : I128Bpf} : x = y ↔ x.toInt = y.toInt := by
  constructor
  · rintro rfl; rfl
  · intro h
    have : x.get = y.get := BitVec.toInt_inj.mp h
    rw [← I128Bpf.new_get x, ← I128Bpf.new_get y, this]

/-- Two stored unsigned values are equal exactly when they hold the same amount. -/
theorem U128Bpf.eq_iff_toNat_eq {x y : U128Bpf} : x = y ↔ x.toNat = y.toNat := by
  constructor
  · rintro rfl; rfl
  · intro h
    have : x.get = y.get := BitVec.eq_of_toNat_eq h
    rw [← U128Bpf.new_get x, ← U128Bpf.new_get y, this]

/-- `new` stores exactly the signed amount it is given. -/
@[simp] theorem I128Bpf.toInt_new (v : BitVec 128) : (I128Bpf.new v).toInt = v.toInt := by
  simp [I128Bpf.toInt, I128Bpf.get_new]

/-- `new` stores exactly the amount it is given. -/
@[simp] theorem U128Bpf.toNat_new (v : BitVec 128) : (U128Bpf.new v).toNat = v.toNat := by
  simp [U128Bpf.toNat, U128Bpf.get_new]

/-! ## Primitive `i128` methods against the meaning -/

/-- A value that fits is stored unchanged by a saturating operation. -/
theorem I128.clamp_of_inRange {z : Int} (h : I128.InRange z) : I128.clamp z = z := by
  simp only [I128.InRange, I128.clamp, I128.MIN, I128.MAX] at *
  by_cases h1 : z < -2 ^ 127 <;> by_cases h2 : 2 ^ 127 - 1 < z <;> simp [h1, h2] <;> omega
/-- A value below `i128::MIN` is stored as exactly `MIN`. -/
theorem I128.clamp_of_lt {z : Int} (h : z < I128.MIN) : I128.clamp z = I128.MIN := by
  simp only [I128.clamp, I128.MIN, I128.MAX] at *
  by_cases h1 : z < -2 ^ 127 <;> by_cases h2 : 2 ^ 127 - 1 < z <;> simp [h1, h2] <;> omega
/-- A value above `i128::MAX` is stored as exactly `MAX`. -/
theorem I128.clamp_of_gt {z : Int} (h : I128.MAX < z) : I128.clamp z = I128.MAX := by
  simp only [I128.clamp, I128.MIN, I128.MAX] at *
  by_cases h1 : z < -2 ^ 127 <;> by_cases h2 : 2 ^ 127 - 1 < z <;> simp [h1, h2] <;> omega

/-- Reducing modulo `2^128` does not change a value that fits in `i128`. -/
theorem bmod128_of_inRange {z : Int} (h : I128.InRange z) : z.bmod (2 ^ 128) = z := by
  unfold I128.InRange I128.MIN I128.MAX at h
  apply Int.bmod_eq_of_le <;> simp <;> omega

/-- Every primitive `i128` value lies in `[MIN, MAX]`. -/
theorem bv_toInt_inRange (a : BitVec 128) : I128.InRange a.toInt := by
  have h1 := BitVec.le_toInt a
  have h2 := @BitVec.toInt_lt 128 a
  unfold I128.InRange I128.MIN I128.MAX
  simp at h1 h2
  omega

/-- The `overflowing_*` flag is clear exactly when the true result fits (fitting side). -/
theorem noOverflow {z : Int} (h : I128.InRange z) :
    (decide (z ≥ 2 ^ (128 - 1)) || decide (z < -2 ^ (128 - 1))) = false := by
  unfold I128.InRange I128.MIN I128.MAX at h; simp; omega
/-- The `overflowing_*` flag is set exactly when the true result does not fit. -/
theorem overflow {z : Int} (h : ¬ I128.InRange z) :
    (decide (z ≥ 2 ^ (128 - 1)) || decide (z < -2 ^ (128 - 1))) = true := by
  unfold I128.InRange I128.MIN I128.MAX at h; simp; omega

/-- A `checked_*` built on an overflow flag returns the true result when it fits, nothing otherwise. -/
theorem map_checked (z : Int) (r : BitVec 128) (hr : r.toInt = z.bmod (2 ^ 128)) :
    (if (decide (z ≥ 2 ^ (128 - 1)) || decide (z < -2 ^ (128 - 1))) = true then none
      else some r).map BitVec.toInt = I128.checked z := by
  unfold I128.checked
  by_cases h : I128.InRange z
  · rw [noOverflow h]; simp [h, hr, bmod128_of_inRange h]
  · rw [overflow h]; simp [h]

/-- `i128::checked_add` returns the true sum or nothing. -/
theorem prim_checkedAdd (a b : BitVec 128) :
    (i128CheckedAdd a b).map BitVec.toInt = I128.checked (a.toInt + b.toInt) :=
  map_checked _ _ (BitVec.toInt_add a b)
/-- `i128::checked_sub` returns the true difference or nothing. -/
theorem prim_checkedSub (a b : BitVec 128) :
    (i128CheckedSub a b).map BitVec.toInt = I128.checked (a.toInt - b.toInt) :=
  map_checked _ _ BitVec.toInt_sub
/-- `i128::checked_mul` returns the true product or nothing. -/
theorem prim_checkedMul (a b : BitVec 128) :
    (i128CheckedMul a b).map BitVec.toInt = I128.checked (a.toInt * b.toInt) :=
  map_checked _ _ (BitVec.toInt_mul a b)

/-- `i128::MIN` is `-2^127`. -/
theorem toInt_i128Min : i128Min.toInt = I128.MIN := by
  simp [i128Min, BitVec.toInt_intMin, I128.MIN]
/-- `i128::MAX` is `2^127 - 1`. -/
theorem toInt_i128Max : i128Max.toInt = I128.MAX := by
  simp [i128Max, BitVec.toInt_intMax, I128.MAX]

/-- `i128::saturating_add` (case split on the sign of `rhs`) is the true sum clamped to the bounds. -/
theorem prim_saturatingAdd (a b : BitVec 128) :
    (i128SaturatingAdd a b).toInt = I128.clamp (a.toInt + b.toInt) := by
  have ha := bv_toInt_inRange a; have hb := bv_toInt_inRange b
  unfold i128SaturatingAdd i128CheckedAdd BitVec.saddOverflow
  by_cases h : I128.InRange (a.toInt + b.toInt)
  · rw [noOverflow h]
    simp [BitVec.toInt_add, bmod128_of_inRange h, I128.clamp_of_inRange h]
  · rw [overflow h]
    unfold i128IsNeg
    unfold I128.InRange I128.MIN I128.MAX at ha hb h
    by_cases hn : b.toInt < 0
    · simp [hn, toInt_i128Min, I128.clamp_of_lt (show a.toInt + b.toInt < I128.MIN by unfold I128.MIN; omega)]
    · simp [hn, toInt_i128Max, I128.clamp_of_gt (show I128.MAX < a.toInt + b.toInt by unfold I128.MAX; omega)]

/-- `i128::saturating_sub` (case split on the sign of `rhs`) is the true difference clamped. -/
theorem prim_saturatingSub (a b : BitVec 128) :
    (i128SaturatingSub a b).toInt = I128.clamp (a.toInt - b.toInt) := by
  have ha := bv_toInt_inRange a; have hb := bv_toInt_inRange b
  unfold i128SaturatingSub i128CheckedSub BitVec.ssubOverflow
  by_cases h : I128.InRange (a.toInt - b.toInt)
  · rw [noOverflow h]
    simp [BitVec.toInt_sub, bmod128_of_inRange h, I128.clamp_of_inRange h]
  · rw [overflow h]
    unfold I128.InRange I128.MIN I128.MAX at ha hb h
    by_cases hn : 0 < b.toInt
    · simp [hn, toInt_i128Min, I128.clamp_of_lt (show a.toInt - b.toInt < I128.MIN by unfold I128.MIN; omega)]
    · simp [hn, toInt_i128Max, I128.clamp_of_gt (show I128.MAX < a.toInt - b.toInt by unfold I128.MAX; omega)]

/-- `i128::saturating_mul` (case split on the signs) is the true product clamped: same signs can only overflow upward, different signs only downward. -/
theorem prim_saturatingMul (a b : BitVec 128) :
    (i128SaturatingMul a b).toInt = I128.clamp (a.toInt * b.toInt) := by
  unfold i128SaturatingMul i128CheckedMul BitVec.smulOverflow
  by_cases h : I128.InRange (a.toInt * b.toInt)
  · rw [noOverflow h]
    simp [BitVec.toInt_mul, bmod128_of_inRange h, I128.clamp_of_inRange h]
  · rw [overflow h]
    unfold i128IsNeg
    unfold I128.InRange I128.MIN I128.MAX at h
    by_cases ha : a.toInt < 0 <;> by_cases hb : b.toInt < 0
    · have hp := Int.mul_pos_of_neg_of_neg ha hb
      simp [ha, hb, toInt_i128Max, I128.clamp_of_gt (show I128.MAX < a.toInt * b.toInt by unfold I128.MAX; omega)]
    · have hp := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt ha) (Int.not_lt.mp hb)
      simp [ha, hb, toInt_i128Min, I128.clamp_of_lt (show a.toInt * b.toInt < I128.MIN by unfold I128.MIN; omega)]
    · have hp := Int.mul_nonpos_of_nonneg_of_nonpos (Int.not_lt.mp ha) (Int.le_of_lt hb)
      simp [ha, hb, toInt_i128Min, I128.clamp_of_lt (show a.toInt * b.toInt < I128.MIN by unfold I128.MIN; omega)]
    · have hp := Int.mul_nonneg (Int.not_lt.mp ha) (Int.not_lt.mp hb)
      simp [ha, hb, toInt_i128Max, I128.clamp_of_gt (show I128.MAX < a.toInt * b.toInt by unfold I128.MAX; omega)]

/-- `i128::saturating_neg` is `-x` clamped, so only `-MIN` is affected. -/
theorem prim_saturatingNeg (a : BitVec 128) :
    (i128SaturatingNeg a).toInt = I128.clamp (-a.toInt) := by
  unfold i128SaturatingNeg; rw [prim_saturatingSub]; simp

/-- `i128::saturating_abs` is `|x|` clamped, so only `|MIN|` is affected. -/
theorem prim_saturatingAbs (a : BitVec 128) :
    (i128SaturatingAbs a).toInt = I128.clamp (a.toInt.natAbs : Int) := by
  unfold i128SaturatingAbs i128IsNeg
  by_cases hn : a.toInt < 0
  · simp only [hn, decide_true, ite_true, prim_saturatingNeg]; congr 1; omega
  · have ha := bv_toInt_inRange a
    have hr : I128.InRange (a.toInt.natAbs : Int) := by unfold I128.InRange at *; omega
    simp only [hn, decide_false]; rw [I128.clamp_of_inRange hr]; simp; omega

/-- A quotient rounded toward zero fits in `i128` unless it is `MIN / -1`: the only overflow of signed division. -/
theorem tdiv_inRange {a b : Int} (ha : I128.InRange a) (hb : b ≠ 0) (hx : ¬ (a = I128.MIN ∧ b = -1)) :
    I128.InRange (a.tdiv b) := by
  unfold I128.InRange I128.MIN I128.MAX at *
  have hn : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  by_cases h2 : 2 ≤ b.natAbs
  · have : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left h2 (by decide)
    omega
  · have h1 : b = 1 ∨ b = -1 := by omega
    rcases h1 with rfl | rfl
    · simp [Int.tdiv_one]; omega
    · simp [Int.tdiv_neg, Int.tdiv_one]; omega
/-- `Ord::cmp` on `i128` is the integer order. -/
theorem prim_cmp (a b : BitVec 128) : i128Cmp a b = compare a.toInt b.toInt := by
  unfold i128Cmp
  by_cases h1 : a.toInt < b.toInt
  · simp [BitVec.slt_iff_toInt_lt.mpr h1, Int.compare_eq_lt.mpr h1]
  · have hs : a.slt b = false := by
      cases h : a.slt b
      · rfl
      · exact absurd (BitVec.slt_iff_toInt_lt.mp h) h1
    by_cases h2 : a.toInt = b.toInt
    · have : a = b := BitVec.toInt_inj.mp h2
      subst this; simp [hs]
    · have hne : a ≠ b := fun h => h2 (h ▸ rfl)
      have hgt : compare a.toInt b.toInt = .gt := Int.compare_eq_gt.mpr (by omega)
      simp [hs, hne, hgt]
/-- `i128::checked_div` (zero and `MIN / -1` guards) returns the true quotient rounded toward zero, or nothing exactly when that quotient does not exist or does not fit. -/
theorem prim_checkedDiv (a b : BitVec 128) :
    (i128CheckedDiv a b).map BitVec.toInt = I128.checkedDiv a.toInt b.toInt := by
  unfold i128CheckedDiv I128.checkedDiv
  have ha := bv_toInt_inRange a
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : b.toInt ≠ 0 := fun h => hb (BitVec.toInt_inj.mp (by simpa using h))
    by_cases hx : a = i128Min ∧ b = -1
    · obtain ⟨rfl, rfl⟩ := hx
      simp [I128.checked, I128.InRange, i128Min, BitVec.toInt_intMin, I128.MIN, I128.MAX, Int.tdiv_neg, Int.tdiv_one]
    · have hx' : ¬ (a.toInt = I128.MIN ∧ b.toInt = -1) := by
        rintro ⟨h1, h2⟩
        apply hx
        constructor
        · apply BitVec.toInt_inj.mp; rw [h1]; simp [i128Min, BitVec.toInt_intMin, I128.MIN]
        · apply BitVec.toInt_inj.mp; rw [h2]; simp
      have hr := tdiv_inRange ha hb' hx'
      have hne : a ≠ BitVec.intMin 128 ∨ b ≠ -1#128 := by
        rcases Classical.em (a = i128Min) with h | h
        · right; intro hb1; exact hx ⟨h, hb1⟩
        · left; exact h
      have hbeq : ((b == 0) || (a == i128Min && b == -1)) = false := by
        cases h0 : (b == 0) <;> cases h1 : (a == i128Min) <;> cases h2 : (b == -1) <;> simp_all
      rw [hbeq]
      simp [hb', I128.checked, hr, BitVec.toInt_sdiv_of_ne_or_ne a b hne]
/-- `i128::unsigned_abs` is the exact magnitude, `2^127` included. -/
theorem prim_unsignedAbs (a : BitVec 128) : (i128UnsignedAbs a).toNat = a.toInt.natAbs := by
  unfold i128UnsignedAbs i128IsNeg
  have hc := BitVec.toInt_eq_toNat_cond a
  have hl := a.isLt
  by_cases hn : a.toInt < 0
  · simp only [hn, decide_true, ite_true, BitVec.toNat_neg]
    split at hc <;> simp at * <;> omega
  · simp only [hn, decide_false]
    split at hc <;> simp at * <;> omega
/-- `i128::wrapping_add` is the true sum reduced into `[MIN, MAX]` modulo `2^128`. -/
theorem prim_wrappingAdd (a b : BitVec 128) :
    (i128WrappingAdd a b).toInt = I128.wrap (a.toInt + b.toInt) := by
  unfold i128WrappingAdd I128.wrap; rw [BitVec.toInt_add]; simp only [Int.bmod_def]; split <;> omega
/-- `i64 as i128` keeps the value. -/
theorem prim_i64 (v : BitVec 64) : (i64AsI128 v).toInt = v.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

/-- An unsigned `checked_*` built on an overflow flag returns the true result when it fits, nothing otherwise. -/
theorem U_map_checked (z : Nat) (r : BitVec 128) (hr : r.toNat = z % 2 ^ 128) :
    (if decide (z ≥ 2 ^ 128) = true then none else some r).map BitVec.toNat = U128.checked z := by
  unfold U128.checked U128.InRange U128.MAX
  by_cases h : z ≥ 2 ^ 128
  · have h' : ¬ z ≤ 2 ^ 128 - 1 := by omega
    simp only [h, h', decide_true, ite_true, ite_false, Option.map_none]
  · have h' : z ≤ 2 ^ 128 - 1 := by omega
    simp only [h, h', decide_false, ite_true, ite_false, Option.map_some, hr]
    simp only [Bool.false_eq_true, ite_false, Option.map_some, hr]
    congr 1; omega
/-- `u128::checked_add` returns the true sum or nothing. -/
theorem U_prim_checkedAdd (a b : BitVec 128) :
    (u128CheckedAdd a b).map BitVec.toNat = U128.checkedAdd a.toNat b.toNat :=
  U_map_checked _ _ (BitVec.toNat_add a b)
/-- `u128::checked_mul` returns the true product or nothing. -/
theorem U_prim_checkedMul (a b : BitVec 128) :
    (u128CheckedMul a b).map BitVec.toNat = U128.checkedMul a.toNat b.toNat :=
  U_map_checked _ _ (BitVec.toNat_mul a b)
/-- `u128::checked_sub` returns the true difference or nothing when it would be negative. -/
theorem U_prim_checkedSub (a b : BitVec 128) :
    (u128CheckedSub a b).map BitVec.toNat = U128.checkedSub a.toNat b.toNat := by
  unfold u128CheckedSub BitVec.usubOverflow U128.checkedSub
  have := a.isLt; have := b.isLt
  by_cases h : a.toNat < b.toNat
  · have h' : ¬ b.toNat ≤ a.toNat := by omega
    simp only [h, h', decide_true, ite_true, ite_false, Option.map_none]
  · have h' : b.toNat ≤ a.toNat := by omega
    simp only [h, h', decide_false, Bool.false_eq_true, ite_true, ite_false, Option.map_some,
      BitVec.toNat_sub]
    congr 1; omega
/-- `u128::checked_div` returns the floor quotient or nothing on a zero divisor. -/
theorem U_prim_checkedDiv (a b : BitVec 128) :
    (u128CheckedDiv a b).map BitVec.toNat = U128.checkedDiv a.toNat b.toNat := by
  unfold u128CheckedDiv U128.checkedDiv
  by_cases h : b = 0
  · subst h; simp
  · have : b.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    have hb : (b == 0) = false := by simpa using h
    simp only [hb, this, Bool.false_eq_true, ite_false, Option.map_some, BitVec.toNat_udiv]
/-- `u128` division returns the floor quotient and panics exactly on a zero divisor. -/
theorem U_prim_div (a b : BitVec 128) :
    (u128Div a b).map BitVec.toNat = U128.div a.toNat b.toNat := by
  unfold u128Div U128.div
  by_cases h : b = 0
  · subst h; rfl
  · have : b.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    have hb : (b == 0) = false := by simpa using h
    simp only [hb, this, Bool.false_eq_true, ite_false]
    show Except.ok (a / b).toNat = _
    rw [BitVec.toNat_udiv]
/-- `u128::saturating_add` caps the true sum at `u128::MAX`. -/
theorem U_prim_saturatingAdd (a b : BitVec 128) :
    (u128SaturatingAdd a b).toNat = U128.saturatingAdd a.toNat b.toNat := by
  unfold u128SaturatingAdd U128.saturatingAdd
  have h := U_prim_checkedAdd a b
  unfold U128.checkedAdd U128.checked U128.InRange at h
  revert h
  cases u128CheckedAdd a b with
  | none =>
    intro h
    by_cases hle : a.toNat + b.toNat ≤ U128.MAX
    · simp [hle] at h
    · simp only [hle, ite_false, Bool.false_eq_true]; simp [u128Max, U128.MAX]
  | some r =>
    intro h
    by_cases hle : a.toNat + b.toNat ≤ U128.MAX
    · simp [hle] at h; simp [hle, h]
    · simp [hle] at h
/-- `u128::saturating_sub` floors the true difference at zero. -/
theorem U_prim_saturatingSub (a b : BitVec 128) :
    (u128SaturatingSub a b).toNat = U128.saturatingSub a.toNat b.toNat := by
  unfold u128SaturatingSub U128.saturatingSub
  have h := U_prim_checkedSub a b
  unfold U128.checkedSub at h
  cases hc : u128CheckedSub a b with
  | none => rw [hc] at h; simp at h; simp; omega
  | some r => rw [hc] at h; simp at h; simp; omega
/-- `u128::saturating_mul` caps the true product at `u128::MAX`. -/
theorem U_prim_saturatingMul (a b : BitVec 128) :
    (u128SaturatingMul a b).toNat = U128.saturatingMul a.toNat b.toNat := by
  unfold u128SaturatingMul U128.saturatingMul
  have h := U_prim_checkedMul a b
  unfold U128.checkedMul U128.checked U128.InRange at h
  revert h
  cases u128CheckedMul a b with
  | none =>
    intro h
    by_cases hle : a.toNat * b.toNat ≤ U128.MAX
    · simp [hle] at h
    · simp only [hle, ite_false, Bool.false_eq_true]; simp [u128Max, U128.MAX]
  | some r =>
    intro h
    by_cases hle : a.toNat * b.toNat ≤ U128.MAX
    · simp [hle] at h; simp [hle, h]
    · simp [hle] at h
/-- `u128::wrapping_add` is the true sum modulo `2^128`. -/
theorem U_prim_wrappingAdd (a b : BitVec 128) :
    (u128WrappingAdd a b).toNat = U128.wrappingAdd a.toNat b.toNat := by
  simp [u128WrappingAdd, U128.wrappingAdd, BitVec.toNat_add]
/-- `Ord::cmp` on `u128` is the integer order. -/
theorem U_prim_cmp (a b : BitVec 128) : u128Cmp a b = compare a.toNat b.toNat := by
  unfold u128Cmp
  by_cases h1 : a.toNat < b.toNat
  · have : a.ult b = true := by simpa [BitVec.ult_iff_lt, BitVec.lt_def] using h1
    simp [this, Nat.compare_eq_lt.mpr h1]
  · have hs : a.ult b = false := by
      cases h : a.ult b
      · rfl
      · exact absurd (by simpa [BitVec.ult_iff_lt, BitVec.lt_def] using h) h1
    by_cases h2 : a.toNat = b.toNat
    · have : a = b := BitVec.eq_of_toNat_eq h2
      subst this; simp [hs]
    · have hne : a ≠ b := fun h => h2 (h ▸ rfl)
      have hgt : compare a.toNat b.toNat = .gt := Nat.compare_eq_gt.mpr (by omega)
      simp [hs, hne, hgt]
/-- `u64 as u128` keeps the value. -/
theorem U_prim_u64 (v : BitVec 64) : (u64AsU128 v).toNat = v.toNat := by
  simp [u64AsU128]; have := v.isLt; omega

/-! ## The deployed `I128` (`[u64; 2]`) computes the meaning -/
namespace I128Bpf

/-- Storing then reading an optional result changes nothing. -/
private theorem map_new_toInt (o : Option (BitVec 128)) :
    (o.map new).map toInt = o.map BitVec.toInt := by
  cases o <;> simp

/-- The constants hold `0`, `i128::MIN` and `i128::MAX`. -/
theorem toInt_ZERO : ZERO.toInt = I128.ZERO := by decide
/-- `I128::MIN` (`[0, 0x8000…]`) holds `-2^127`. -/
theorem toInt_MIN : MIN.toInt = I128.MIN := by decide
/-- `I128::MAX` (`[u64::MAX, 0x7FFF…]`) holds `2^127 - 1`. -/
theorem toInt_MAX : MAX.toInt = I128.MAX := by decide

/-- Every stored signed amount is an `i128`. -/
theorem toInt_inRange (x : I128Bpf) : I128.InRange x.toInt := bv_toInt_inRange x.get

/-- `set` leaves exactly `val` in the slot, whatever was there. -/
theorem toInt_set (x : I128Bpf) (v : BitVec 128) : (x.set v).toInt = I128.set x.toInt v.toInt := by
  have : x.set v = new v := rfl
  rw [this, toInt_new]; rfl

/-- `checked_add` adds exactly or refuses: it never wraps or clamps a balance. -/
theorem checkedAdd_spec (x : I128Bpf) (r : BitVec 128) :
    (x.checkedAdd r).map toInt = I128.checkedAdd x.toInt r.toInt := by
  simp only [checkedAdd, map_new_toInt, prim_checkedAdd]; rfl
/-- `checked_sub` subtracts exactly or refuses. -/
theorem checkedSub_spec (x : I128Bpf) (r : BitVec 128) :
    (x.checkedSub r).map toInt = I128.checkedSub x.toInt r.toInt := by
  simp only [checkedSub, map_new_toInt, prim_checkedSub]; rfl
/-- `checked_mul` multiplies exactly or refuses. -/
theorem checkedMul_spec (x : I128Bpf) (r : BitVec 128) :
    (x.checkedMul r).map toInt = I128.checkedMul x.toInt r.toInt := by
  simp only [checkedMul, map_new_toInt, prim_checkedMul]; rfl
/-- `checked_div` gives the quotient rounded toward zero, or refuses on a zero divisor and on
`MIN / -1`. -/
theorem checkedDiv_spec (x : I128Bpf) (r : BitVec 128) :
    (x.checkedDiv r).map toInt = I128.checkedDiv x.toInt r.toInt := by
  simp only [checkedDiv, map_new_toInt, prim_checkedDiv]; rfl
/-- `saturating_add` is the exact sum pushed to the nearest `i128` bound. -/
theorem saturatingAdd_spec (x : I128Bpf) (r : BitVec 128) :
    (x.saturatingAdd r).toInt = I128.saturatingAdd x.toInt r.toInt := by
  rw [saturatingAdd, toInt_new, prim_saturatingAdd]; rfl
/-- `saturating_add_i128`: same with an `I128` operand. -/
theorem saturatingAddI128_spec (x r : I128Bpf) :
    (x.saturatingAddI128 r).toInt = I128.saturatingAddI128 x.toInt r.toInt := by
  rw [saturatingAddI128, toInt_new, prim_saturatingAdd]; rfl
/-- `saturating_sub` is the exact difference pushed to the nearest bound. -/
theorem saturatingSub_spec (x : I128Bpf) (r : BitVec 128) :
    (x.saturatingSub r).toInt = I128.saturatingSub x.toInt r.toInt := by
  rw [saturatingSub, toInt_new, prim_saturatingSub]; rfl
/-- `saturating_sub_i128`: same with an `I128` operand. -/
theorem saturatingSubI128_spec (x r : I128Bpf) :
    (x.saturatingSubI128 r).toInt = I128.saturatingSubI128 x.toInt r.toInt := by
  rw [saturatingSubI128, toInt_new, prim_saturatingSub]; rfl
/-- `wrapping_add` is the exact sum modulo `2^128`, read back as a signed amount. -/
theorem wrappingAdd_spec (x : I128Bpf) (r : BitVec 128) :
    (x.wrappingAdd r).toInt = I128.wrappingAdd x.toInt r.toInt := by
  rw [wrappingAdd, toInt_new, prim_wrappingAdd]; rfl
/-- `abs` is `|x|` except that `abs(MIN)` is `MAX`, one unit short. -/
theorem abs_spec (x : I128Bpf) : x.abs.toInt = I128.abs x.toInt := by
  rw [abs, toInt_new, prim_saturatingAbs]; rfl
/-- `unsigned_abs` is exactly `|x|`, including `2^127` for `MIN`. -/
theorem unsignedAbs_spec (x : I128Bpf) : x.unsignedAbs.toNat = I128.unsignedAbs x.toInt := by
  rw [unsignedAbs, prim_unsignedAbs]; rfl
/-- `is_zero`, which reads the two halves, is true exactly for a zero amount. -/
theorem isZero_spec (x : I128Bpf) : x.isZero = I128.isZero x.toInt := by
  have h1 : x.isZero = true ↔ x = ZERO := by
    cases x; simp [isZero, ZERO]
  have h2 : I128.isZero x.toInt = true ↔ x = ZERO := by
    rw [eq_iff_toInt_eq, toInt_ZERO]; simp [I128.isZero, I128.ZERO]
  exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)
/-- `is_negative`, which reads only the top bit of the high half, is true exactly for a
negative amount. -/
theorem isNegative_spec (x : I128Bpf) : x.isNegative = I128.isNegative x.toInt := by
  unfold isNegative I128.isNegative toInt
  rw [← BitVec.msb_eq_toInt, ← BitVec.msb_eq_toInt]
  simp [BitVec.msb_eq_getLsbD_last, get, u64As128, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
/-- `is_positive` (`!is_zero && !is_negative`) is true exactly for a strictly positive amount. -/
theorem isPositive_spec (x : I128Bpf) : x.isPositive = I128.isPositive x.toInt := by
  unfold isPositive
  rw [isZero_spec, isNegative_spec]
  unfold I128.isZero I128.isNegative I128.isPositive
  by_cases h0 : x.toInt = 0
  · simp [h0]
  · by_cases h1 : x.toInt < 0
    · have : ¬ 0 < x.toInt := by omega
      simp [h0, h1, this]
    · have : 0 < x.toInt := by omega
      simp [h0, h1, this]
/-- `Default` is zero. -/
theorem default_spec : default.toInt = I128.default := toInt_ZERO
/-- `Debug` prints `I128(<amount>)`. -/
theorem debugFmt_spec (x : I128Bpf) : x.debugFmt = I128.debugFmt x.toInt := rfl
/-- `Display` prints the amount. -/
theorem displayFmt_spec (x : I128Bpf) : x.displayFmt = I128.displayFmt x.toInt := rfl
/-- `From<i128>` stores the amount unchanged. -/
theorem fromI128_spec (v : BitVec 128) : (fromI128 v).toInt = I128.fromI128 v.toInt :=
  toInt_new v
/-- `From<i64>` stores the `i64` amount unchanged (sign extended). -/
theorem fromI64_spec (v : BitVec 64) : (fromI64 v).toInt = I128.fromI64 v.toInt := by
  simp [fromI64, prim_i64, I128.fromI64]
/-- `From<I128> for i128` returns the stored amount. -/
theorem intoI128_spec (x : I128Bpf) : (intoI128 x).toInt = I128.intoI128 x.toInt := rfl
/-- `Ord` orders stored values by the amounts they hold. -/
theorem cmp_spec (x y : I128Bpf) : x.cmp y = I128.cmp x.toInt y.toInt := prim_cmp _ _
/-- `PartialOrd` agrees with `Ord`. -/
theorem partialCmp_spec (x y : I128Bpf) : x.partialCmp y = I128.partialCmp x.toInt y.toInt := by
  simp [partialCmp, I128.partialCmp, cmp_spec]
/-- The derived `PartialEq` (half by half) is equality of amounts. -/
theorem eq_spec (x y : I128Bpf) : x.eq y = I128.eq x.toInt y.toInt := by
  have h1 : x.eq y = true ↔ x = y := by
    cases x; cases y; simp [eq]
  have h2 : I128.eq x.toInt y.toInt = true ↔ x = y := by
    rw [eq_iff_toInt_eq]; simp [I128.eq]
  exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)
/-- `+ i128` saturates. -/
theorem add_spec (x : I128Bpf) (r : BitVec 128) : (x.add r).toInt = I128.add x.toInt r.toInt := by
  rw [add, toInt_new, prim_saturatingAdd]; rfl
/-- `+ I128` saturates. -/
theorem addI128_spec (x r : I128Bpf) : (x.addI128 r).toInt = I128.addI128 x.toInt r.toInt := by
  rw [addI128, toInt_new, prim_saturatingAdd]; rfl
/-- `- i128` saturates. -/
theorem sub_spec (x : I128Bpf) (r : BitVec 128) : (x.sub r).toInt = I128.sub x.toInt r.toInt := by
  rw [sub, toInt_new, prim_saturatingSub]; rfl
/-- `- I128` saturates. -/
theorem subI128_spec (x r : I128Bpf) : (x.subI128 r).toInt = I128.subI128 x.toInt r.toInt := by
  rw [subI128, toInt_new, prim_saturatingSub]; rfl
/-- `* i128` saturates. -/
theorem mul_spec (x : I128Bpf) (r : BitVec 128) : (x.mul r).toInt = I128.mul x.toInt r.toInt := by
  rw [mul, toInt_new, prim_saturatingMul]; rfl
/-- Unary `-` saturates: `-MIN` is `MAX`. -/
theorem neg_spec (x : I128Bpf) : x.neg.toInt = I128.neg x.toInt := by
  rw [neg, toInt_new, prim_saturatingNeg]; rfl
/-- `+=` saturates. -/
theorem addAssign_spec (x : I128Bpf) (r : BitVec 128) :
    (x.addAssign r).toInt = I128.addAssign x.toInt r.toInt := add_spec x r
/-- `-=` saturates. -/
theorem subAssign_spec (x : I128Bpf) (r : BitVec 128) :
    (x.subAssign r).toInt = I128.subAssign x.toInt r.toInt := sub_spec x r

end I128Bpf

/-! ## The deployed `U128` (`[u64; 2]`) computes the meaning -/
namespace U128Bpf

/-- Storing then reading an optional result changes nothing. -/
private theorem map_new_toNat (o : Option (BitVec 128)) :
    (o.map new).map toNat = o.map BitVec.toNat := by
  cases o <;> simp

/-- `U128::ZERO` holds 0. -/
theorem toNat_ZERO : ZERO.toNat = U128.ZERO := by decide
/-- `U128::MAX` (`[u64::MAX, u64::MAX]`) holds `2^128 - 1`. -/
theorem toNat_MAX : MAX.toNat = U128.MAX := by decide

/-- Every stored amount is a `u128`. -/
theorem toNat_inRange (x : U128Bpf) : U128.InRange x.toNat := by
  have := x.get.isLt; unfold U128.InRange U128.MAX toNat; omega

/-- `set` leaves exactly `val` in the slot. -/
theorem toNat_set (x : U128Bpf) (v : BitVec 128) : (x.set v).toNat = U128.set x.toNat v.toNat := by
  have : x.set v = new v := rfl
  rw [this, toNat_new]; rfl

/-- `checked_add` adds exactly or refuses above `u128::MAX`. -/
theorem checkedAdd_spec (x : U128Bpf) (r : BitVec 128) :
    (x.checkedAdd r).map toNat = U128.checkedAdd x.toNat r.toNat := by
  simp only [checkedAdd, map_new_toNat, U_prim_checkedAdd]; rfl
/-- `checked_sub` subtracts exactly or refuses below zero: no balance can go negative. -/
theorem checkedSub_spec (x : U128Bpf) (r : BitVec 128) :
    (x.checkedSub r).map toNat = U128.checkedSub x.toNat r.toNat := by
  simp only [checkedSub, map_new_toNat, U_prim_checkedSub]; rfl
/-- `checked_mul` multiplies exactly or refuses. -/
theorem checkedMul_spec (x : U128Bpf) (r : BitVec 128) :
    (x.checkedMul r).map toNat = U128.checkedMul x.toNat r.toNat := by
  simp only [checkedMul, map_new_toNat, U_prim_checkedMul]; rfl
/-- `checked_div` is the floor quotient, refusing a zero divisor. -/
theorem checkedDiv_spec (x : U128Bpf) (r : BitVec 128) :
    (x.checkedDiv r).map toNat = U128.checkedDiv x.toNat r.toNat := by
  simp only [checkedDiv, map_new_toNat, U_prim_checkedDiv]; rfl
/-- `saturating_add` caps the sum at `u128::MAX`. -/
theorem saturatingAdd_spec (x : U128Bpf) (r : BitVec 128) :
    (x.saturatingAdd r).toNat = U128.saturatingAdd x.toNat r.toNat := by
  rw [saturatingAdd, toNat_new, U_prim_saturatingAdd]; rfl
/-- `saturating_add_u128`: same with a `U128` operand. -/
theorem saturatingAddU128_spec (x r : U128Bpf) :
    (x.saturatingAddU128 r).toNat = U128.saturatingAddU128 x.toNat r.toNat := by
  rw [saturatingAddU128, toNat_new, U_prim_saturatingAdd]; rfl
/-- `saturating_sub` floors the difference at zero. -/
theorem saturatingSub_spec (x : U128Bpf) (r : BitVec 128) :
    (x.saturatingSub r).toNat = U128.saturatingSub x.toNat r.toNat := by
  rw [saturatingSub, toNat_new, U_prim_saturatingSub]; rfl
/-- `saturating_sub_u128`: same with a `U128` operand. -/
theorem saturatingSubU128_spec (x r : U128Bpf) :
    (x.saturatingSubU128 r).toNat = U128.saturatingSubU128 x.toNat r.toNat := by
  rw [saturatingSubU128, toNat_new, U_prim_saturatingSub]; rfl
/-- `saturating_mul` caps the product at `u128::MAX`. -/
theorem saturatingMul_spec (x : U128Bpf) (r : BitVec 128) :
    (x.saturatingMul r).toNat = U128.saturatingMul x.toNat r.toNat := by
  rw [saturatingMul, toNat_new, U_prim_saturatingMul]; rfl
/-- `wrapping_add` is the sum modulo `2^128`. -/
theorem wrappingAdd_spec (x : U128Bpf) (r : BitVec 128) :
    (x.wrappingAdd r).toNat = U128.wrappingAdd x.toNat r.toNat := by
  rw [wrappingAdd, toNat_new]; exact U_prim_wrappingAdd _ _
/-- `max` holds the larger amount. -/
theorem max_spec (x y : U128Bpf) : (x.max y).toNat = U128.max x.toNat y.toNat := by
  unfold max U128.max toNat
  by_cases h : y.get.toNat ≤ x.get.toNat
  · have : y.get.ule x.get = true := by simpa [BitVec.ule_iff_le, BitVec.le_def] using h
    simp [this, h]
  · have : y.get.ule x.get = false := by
      cases e : y.get.ule x.get
      · rfl
      · exact absurd (by simpa [BitVec.ule_iff_le, BitVec.le_def] using e) h
    simp [this, show ¬ x.get.toNat ≥ y.get.toNat from h]
/-- `min` holds the smaller amount. -/
theorem min_spec (x y : U128Bpf) : (x.min y).toNat = U128.min x.toNat y.toNat := by
  unfold min U128.min toNat
  by_cases h : x.get.toNat ≤ y.get.toNat
  · have : x.get.ule y.get = true := by simpa [BitVec.ule_iff_le, BitVec.le_def] using h
    simp [this, h]
  · have : x.get.ule y.get = false := by
      cases e : x.get.ule y.get
      · rfl
      · exact absurd (by simpa [BitVec.ule_iff_le, BitVec.le_def] using e) h
    simp [this, h]
/-- `is_zero`, reading the two halves, is true exactly for a zero amount. -/
theorem isZero_spec (x : U128Bpf) : x.isZero = U128.isZero x.toNat := by
  have h1 : x.isZero = true ↔ x = ZERO := by
    cases x; simp [isZero, ZERO]
  have h2 : U128.isZero x.toNat = true ↔ x = ZERO := by
    rw [eq_iff_toNat_eq, toNat_ZERO]; simp [U128.isZero, U128.ZERO]
  exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)
/-- `Default` is zero. -/
theorem default_spec : default.toNat = U128.default := toNat_ZERO
/-- `Debug` prints `U128(<amount>)`. -/
theorem debugFmt_spec (x : U128Bpf) : x.debugFmt = U128.debugFmt x.toNat := rfl
/-- `Display` prints the amount. -/
theorem displayFmt_spec (x : U128Bpf) : x.displayFmt = U128.displayFmt x.toNat := rfl
/-- `From<u128>` stores the amount unchanged. -/
theorem fromU128_spec (v : BitVec 128) : (fromU128 v).toNat = U128.fromU128 v.toNat :=
  toNat_new v
/-- `From<u64>` stores the `u64` amount unchanged. -/
theorem fromU64_spec (v : BitVec 64) : (fromU64 v).toNat = U128.fromU64 v.toNat := by
  rw [fromU64, toNat_new, U_prim_u64]; rfl
/-- `From<U128> for u128` returns the stored amount. -/
theorem intoU128_spec (x : U128Bpf) : (intoU128 x).toNat = U128.intoU128 x.toNat := rfl
/-- `Ord` orders stored values by amount. -/
theorem cmp_spec (x y : U128Bpf) : x.cmp y = U128.cmp x.toNat y.toNat := U_prim_cmp _ _
/-- `PartialOrd` agrees with `Ord`. -/
theorem partialCmp_spec (x y : U128Bpf) : x.partialCmp y = U128.partialCmp x.toNat y.toNat := by
  simp [partialCmp, U128.partialCmp, cmp_spec]
/-- The derived `PartialEq` (half by half) is equality of amounts. -/
theorem eq_spec (x y : U128Bpf) : x.eq y = U128.eq x.toNat y.toNat := by
  have h1 : x.eq y = true ↔ x = y := by
    cases x; cases y; simp [eq]
  have h2 : U128.eq x.toNat y.toNat = true ↔ x = y := by
    rw [eq_iff_toNat_eq]; simp [U128.eq]
  exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)
/-- `+ u128` saturates at `u128::MAX`. -/
theorem add_spec (x : U128Bpf) (r : BitVec 128) : (x.add r).toNat = U128.add x.toNat r.toNat := by
  rw [add, toNat_new, U_prim_saturatingAdd]; rfl
/-- `+ U128` saturates at `u128::MAX`. -/
theorem addU128_spec (x r : U128Bpf) : (x.addU128 r).toNat = U128.addU128 x.toNat r.toNat := by
  rw [addU128, toNat_new, U_prim_saturatingAdd]; rfl
/-- `- u128` floors at zero. -/
theorem sub_spec (x : U128Bpf) (r : BitVec 128) : (x.sub r).toNat = U128.sub x.toNat r.toNat := by
  rw [sub, toNat_new, U_prim_saturatingSub]; rfl
/-- `- U128` floors at zero. -/
theorem subU128_spec (x r : U128Bpf) : (x.subU128 r).toNat = U128.subU128 x.toNat r.toNat := by
  rw [subU128, toNat_new, U_prim_saturatingSub]; rfl
/-- `* u128` saturates at `u128::MAX`. -/
theorem mul_spec (x : U128Bpf) (r : BitVec 128) : (x.mul r).toNat = U128.mul x.toNat r.toNat := by
  rw [mul, toNat_new, U_prim_saturatingMul]; rfl
/-- `* U128` saturates at `u128::MAX`. -/
theorem mulU128_spec (x r : U128Bpf) : (x.mulU128 r).toNat = U128.mulU128 x.toNat r.toNat := by
  rw [mulU128, toNat_new, U_prim_saturatingMul]; rfl
/-- Storing then reading a division result changes nothing. -/
private theorem map_new_div (e : Except RustPanic (BitVec 128)) :
    (e.map new).map toNat = e.map BitVec.toNat := by
  cases e <;> simp [Except.map]
/-- `/ u128` is the floor quotient and panics on a zero divisor. -/
theorem div_spec (x : U128Bpf) (r : BitVec 128) :
    (x.div r).map toNat = U128.div x.toNat r.toNat := by
  rw [div, map_new_div]; exact U_prim_div _ _
/-- `/ U128` is the floor quotient and panics on a zero divisor. -/
theorem divU128_spec (x r : U128Bpf) :
    (x.divU128 r).map toNat = U128.divU128 x.toNat r.toNat := by
  rw [divU128, map_new_div]; exact U_prim_div _ _
/-- `+=` saturates. -/
theorem addAssign_spec (x : U128Bpf) (r : BitVec 128) :
    (x.addAssign r).toNat = U128.addAssign x.toNat r.toNat := add_spec x r
/-- `-=` floors at zero. -/
theorem subAssign_spec (x : U128Bpf) (r : BitVec 128) :
    (x.subAssign r).toNat = U128.subAssign x.toNat r.toNat := sub_spec x r

end U128Bpf

/-! ## The Kani newtypes compute the same meaning -/
namespace I128Kani

/-- Storing then reading an optional result changes nothing. -/
private theorem map_new_toInt (o : Option (BitVec 128)) :
    (o.map new).map toInt = o.map BitVec.toInt := by
  cases o <;> rfl

/-- Kani `checkedAdd` agrees with the meaning. -/
theorem checkedAdd_spec (x : I128Kani) (r : BitVec 128) :
    (x.checkedAdd r).map toInt = I128.checkedAdd x.toInt r.toInt := by
  simp only [checkedAdd, map_new_toInt, prim_checkedAdd]; rfl
/-- Kani `checkedSub` agrees with the meaning. -/
theorem checkedSub_spec (x : I128Kani) (r : BitVec 128) :
    (x.checkedSub r).map toInt = I128.checkedSub x.toInt r.toInt := by
  simp only [checkedSub, map_new_toInt, prim_checkedSub]; rfl
/-- Kani `checkedMul` agrees with the meaning. -/
theorem checkedMul_spec (x : I128Kani) (r : BitVec 128) :
    (x.checkedMul r).map toInt = I128.checkedMul x.toInt r.toInt := by
  simp only [checkedMul, map_new_toInt, prim_checkedMul]; rfl
/-- Kani `checkedDiv` agrees with the meaning. -/
theorem checkedDiv_spec (x : I128Kani) (r : BitVec 128) :
    (x.checkedDiv r).map toInt = I128.checkedDiv x.toInt r.toInt := by
  simp only [checkedDiv, map_new_toInt, prim_checkedDiv]; rfl
/-- Kani `saturatingAdd` agrees with the meaning. -/
theorem saturatingAdd_spec (x : I128Kani) (r : BitVec 128) : (x.saturatingAdd r).toInt = I128.saturatingAdd x.toInt r.toInt :=
  prim_saturatingAdd _ _
/-- Kani `saturatingSub` agrees with the meaning. -/
theorem saturatingSub_spec (x : I128Kani) (r : BitVec 128) : (x.saturatingSub r).toInt = I128.saturatingSub x.toInt r.toInt :=
  prim_saturatingSub _ _
/-- Kani `saturatingAddI128` agrees with the meaning. -/
theorem saturatingAddI128_spec (x : I128Kani) (r : I128Kani) : (x.saturatingAddI128 r).toInt = I128.saturatingAddI128 x.toInt r.toInt :=
  prim_saturatingAdd _ _
/-- Kani `saturatingSubI128` agrees with the meaning. -/
theorem saturatingSubI128_spec (x : I128Kani) (r : I128Kani) : (x.saturatingSubI128 r).toInt = I128.saturatingSubI128 x.toInt r.toInt :=
  prim_saturatingSub _ _
/-- Kani `wrappingAdd` agrees with the meaning. -/
theorem wrappingAdd_spec (x : I128Kani) (r : BitVec 128) : (x.wrappingAdd r).toInt = I128.wrappingAdd x.toInt r.toInt :=
  prim_wrappingAdd _ _
/-- Kani `add` agrees with the meaning. -/
theorem add_spec (x : I128Kani) (r : BitVec 128) : (x.add r).toInt = I128.add x.toInt r.toInt :=
  prim_saturatingAdd _ _
/-- Kani `addI128` agrees with the meaning. -/
theorem addI128_spec (x : I128Kani) (r : I128Kani) : (x.addI128 r).toInt = I128.addI128 x.toInt r.toInt :=
  prim_saturatingAdd _ _
/-- Kani `sub` agrees with the meaning. -/
theorem sub_spec (x : I128Kani) (r : BitVec 128) : (x.sub r).toInt = I128.sub x.toInt r.toInt :=
  prim_saturatingSub _ _
/-- Kani `subI128` agrees with the meaning. -/
theorem subI128_spec (x : I128Kani) (r : I128Kani) : (x.subI128 r).toInt = I128.subI128 x.toInt r.toInt :=
  prim_saturatingSub _ _
/-- Kani `addAssign` agrees with the meaning. -/
theorem addAssign_spec (x : I128Kani) (r : BitVec 128) : (x.addAssign r).toInt = I128.addAssign x.toInt r.toInt :=
  prim_saturatingAdd _ _
/-- Kani `subAssign` agrees with the meaning. -/
theorem subAssign_spec (x : I128Kani) (r : BitVec 128) : (x.subAssign r).toInt = I128.subAssign x.toInt r.toInt :=
  prim_saturatingSub _ _
/-- Kani `abs` agrees with the meaning. -/
theorem abs_spec (x : I128Kani) : x.abs.toInt = I128.abs x.toInt := prim_saturatingAbs _
/-- Kani unary `-` agrees with the meaning. -/
theorem neg_spec (x : I128Kani) : x.neg.toInt = I128.neg x.toInt := prim_saturatingNeg _
/-- Kani `unsigned_abs` agrees with the meaning. -/
theorem unsignedAbs_spec (x : I128Kani) : x.unsignedAbs.toNat = I128.unsignedAbs x.toInt :=
  prim_unsignedAbs _
/-- Kani `is_zero` agrees with the meaning. -/
theorem isZero_spec (x : I128Kani) : x.isZero = I128.isZero x.toInt := by
  unfold isZero I128.isZero toInt
  by_cases h : x.val = 0
  · simp [h]
  · have : x.val.toInt ≠ 0 := fun e => h (BitVec.toInt_inj.mp (by simpa using e))
    rw [show (x.val == 0) = false by simpa using h, show (x.val.toInt == 0) = false by simpa using this]
/-- Kani `is_negative` agrees with the meaning. -/
theorem isNegative_spec (x : I128Kani) : x.isNegative = I128.isNegative x.toInt := rfl
/-- Kani `is_positive` agrees with the meaning. -/
theorem isPositive_spec (x : I128Kani) : x.isPositive = I128.isPositive x.toInt := rfl
/-- Kani `Ord` agrees with the meaning. -/
theorem cmp_spec (x y : I128Kani) : x.cmp y = I128.cmp x.toInt y.toInt := prim_cmp _ _
/-- Kani `PartialOrd` agrees with the meaning. -/
theorem partialCmp_spec (x y : I128Kani) : x.partialCmp y = I128.partialCmp x.toInt y.toInt := by
  simp [partialCmp, I128.partialCmp, cmp_spec]
/-- Kani derived `PartialEq` agrees with the meaning. -/
theorem eq_spec (x y : I128Kani) : x.eq y = I128.eq x.toInt y.toInt := by
  unfold eq I128.eq toInt
  by_cases h : x.val = y.val
  · rw [h]; simp
  · have : x.val.toInt ≠ y.val.toInt := fun e => h (BitVec.toInt_inj.mp e)
    rw [show (x.val == y.val) = false by simpa using h, show (x.val.toInt == y.val.toInt) = false by simpa using this]
/-- Kani `From<i64>` agrees with the meaning. -/
theorem fromI64_spec (v : BitVec 64) : (fromI64 v).toInt = I128.fromI64 v.toInt := prim_i64 v
/-- Kani constants hold `0`, `MIN`, `MAX`. -/
theorem toInt_consts : ZERO.toInt = I128.ZERO ∧ MIN.toInt = I128.MIN ∧ MAX.toInt = I128.MAX :=
  ⟨by decide, toInt_i128Min, toInt_i128Max⟩

end I128Kani

namespace U128Kani

/-- Storing then reading an optional result changes nothing. -/
private theorem map_new_toNat (o : Option (BitVec 128)) :
    (o.map new).map toNat = o.map BitVec.toNat := by
  cases o <;> rfl

/-- Kani `checkedAdd` agrees with the meaning. -/
theorem checkedAdd_spec (x : U128Kani) (r : BitVec 128) :
    (x.checkedAdd r).map toNat = U128.checkedAdd x.toNat r.toNat := by
  simp only [checkedAdd, map_new_toNat, U_prim_checkedAdd]; rfl
/-- Kani `checkedSub` agrees with the meaning. -/
theorem checkedSub_spec (x : U128Kani) (r : BitVec 128) :
    (x.checkedSub r).map toNat = U128.checkedSub x.toNat r.toNat := by
  simp only [checkedSub, map_new_toNat, U_prim_checkedSub]; rfl
/-- Kani `checkedMul` agrees with the meaning. -/
theorem checkedMul_spec (x : U128Kani) (r : BitVec 128) :
    (x.checkedMul r).map toNat = U128.checkedMul x.toNat r.toNat := by
  simp only [checkedMul, map_new_toNat, U_prim_checkedMul]; rfl
/-- Kani `checkedDiv` agrees with the meaning. -/
theorem checkedDiv_spec (x : U128Kani) (r : BitVec 128) :
    (x.checkedDiv r).map toNat = U128.checkedDiv x.toNat r.toNat := by
  simp only [checkedDiv, map_new_toNat, U_prim_checkedDiv]; rfl
/-- Kani `saturatingAdd` agrees with the meaning. -/
theorem saturatingAdd_spec (x : U128Kani) (r : BitVec 128) : (x.saturatingAdd r).toNat = U128.saturatingAdd x.toNat r.toNat :=
  U_prim_saturatingAdd _ _
/-- Kani `saturatingSub` agrees with the meaning. -/
theorem saturatingSub_spec (x : U128Kani) (r : BitVec 128) : (x.saturatingSub r).toNat = U128.saturatingSub x.toNat r.toNat :=
  U_prim_saturatingSub _ _
/-- Kani `saturatingAddU128` agrees with the meaning. -/
theorem saturatingAddU128_spec (x : U128Kani) (r : U128Kani) : (x.saturatingAddU128 r).toNat = U128.saturatingAddU128 x.toNat r.toNat :=
  U_prim_saturatingAdd _ _
/-- Kani `saturatingSubU128` agrees with the meaning. -/
theorem saturatingSubU128_spec (x : U128Kani) (r : U128Kani) : (x.saturatingSubU128 r).toNat = U128.saturatingSubU128 x.toNat r.toNat :=
  U_prim_saturatingSub _ _
/-- Kani `saturatingMul` agrees with the meaning. -/
theorem saturatingMul_spec (x : U128Kani) (r : BitVec 128) : (x.saturatingMul r).toNat = U128.saturatingMul x.toNat r.toNat :=
  U_prim_saturatingMul _ _
/-- Kani `wrappingAdd` agrees with the meaning. -/
theorem wrappingAdd_spec (x : U128Kani) (r : BitVec 128) : (x.wrappingAdd r).toNat = U128.wrappingAdd x.toNat r.toNat :=
  U_prim_wrappingAdd _ _
/-- Kani `add` agrees with the meaning. -/
theorem add_spec (x : U128Kani) (r : BitVec 128) : (x.add r).toNat = U128.add x.toNat r.toNat :=
  U_prim_saturatingAdd _ _
/-- Kani `addU128` agrees with the meaning. -/
theorem addU128_spec (x : U128Kani) (r : U128Kani) : (x.addU128 r).toNat = U128.addU128 x.toNat r.toNat :=
  U_prim_saturatingAdd _ _
/-- Kani `sub` agrees with the meaning. -/
theorem sub_spec (x : U128Kani) (r : BitVec 128) : (x.sub r).toNat = U128.sub x.toNat r.toNat :=
  U_prim_saturatingSub _ _
/-- Kani `subU128` agrees with the meaning. -/
theorem subU128_spec (x : U128Kani) (r : U128Kani) : (x.subU128 r).toNat = U128.subU128 x.toNat r.toNat :=
  U_prim_saturatingSub _ _
/-- Kani `mul` agrees with the meaning. -/
theorem mul_spec (x : U128Kani) (r : BitVec 128) : (x.mul r).toNat = U128.mul x.toNat r.toNat :=
  U_prim_saturatingMul _ _
/-- Kani `mulU128` agrees with the meaning. -/
theorem mulU128_spec (x : U128Kani) (r : U128Kani) : (x.mulU128 r).toNat = U128.mulU128 x.toNat r.toNat :=
  U_prim_saturatingMul _ _
/-- Kani `addAssign` agrees with the meaning. -/
theorem addAssign_spec (x : U128Kani) (r : BitVec 128) : (x.addAssign r).toNat = U128.addAssign x.toNat r.toNat :=
  U_prim_saturatingAdd _ _
/-- Kani `subAssign` agrees with the meaning. -/
theorem subAssign_spec (x : U128Kani) (r : BitVec 128) : (x.subAssign r).toNat = U128.subAssign x.toNat r.toNat :=
  U_prim_saturatingSub _ _
/-- Kani `/` agrees with the meaning (including the panic on zero). -/
theorem div_spec (x : U128Kani) (r : BitVec 128) :
    (x.div r).map toNat = U128.div x.toNat r.toNat := by
  have h := U_prim_div x.val r
  unfold div; revert h; generalize u128Div x.val r = e; cases e <;> intro h <;> exact h
/-- Kani `/ U128` agrees with the meaning. -/
theorem divU128_spec (x r : U128Kani) :
    (x.divU128 r).map toNat = U128.divU128 x.toNat r.toNat := by
  have h := U_prim_div x.val r.val
  unfold divU128 U128.divU128; revert h; generalize u128Div x.val r.val = e
  cases e <;> intro h <;> exact h
/-- Kani `max` agrees with the meaning. -/
theorem max_spec (x y : U128Kani) : (x.max y).toNat = U128.max x.toNat y.toNat := by
  unfold max U128.max toNat
  by_cases h : y.val.toNat ≤ x.val.toNat
  · have : y.val.ule x.val = true := by simpa [BitVec.ule_iff_le, BitVec.le_def] using h
    simp [this, h]
  · have : y.val.ule x.val = false := by
      cases e : y.val.ule x.val
      · rfl
      · exact absurd (by simpa [BitVec.ule_iff_le, BitVec.le_def] using e) h
    simp [this, show ¬ x.val.toNat ≥ y.val.toNat from h]
/-- Kani `min` agrees with the meaning. -/
theorem min_spec (x y : U128Kani) : (x.min y).toNat = U128.min x.toNat y.toNat := by
  unfold min U128.min toNat
  by_cases h : x.val.toNat ≤ y.val.toNat
  · have : x.val.ule y.val = true := by simpa [BitVec.ule_iff_le, BitVec.le_def] using h
    simp [this, h]
  · have : x.val.ule y.val = false := by
      cases e : x.val.ule y.val
      · rfl
      · exact absurd (by simpa [BitVec.ule_iff_le, BitVec.le_def] using e) h
    simp [this, h]
/-- Kani `is_zero` agrees with the meaning. -/
theorem isZero_spec (x : U128Kani) : x.isZero = U128.isZero x.toNat := by
  unfold isZero U128.isZero toNat
  by_cases h : x.val = 0
  · simp [h]
  · have : x.val.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [show (x.val == 0) = false by simpa using h, show (x.val.toNat == 0) = false by simpa using this]
/-- Kani `Ord` agrees with the meaning. -/
theorem cmp_spec (x y : U128Kani) : x.cmp y = U128.cmp x.toNat y.toNat := U_prim_cmp _ _
/-- Kani derived `PartialEq` agrees with the meaning. -/
theorem eq_spec (x y : U128Kani) : x.eq y = U128.eq x.toNat y.toNat := by
  unfold eq U128.eq toNat
  by_cases h : x.val = y.val
  · rw [h]; simp
  · have : x.val.toNat ≠ y.val.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [show (x.val == y.val) = false by simpa using h, show (x.val.toNat == y.val.toNat) = false by simpa using this]
/-- Kani `PartialOrd` agrees with the meaning. -/
theorem partialCmp_spec (x y : U128Kani) : x.partialCmp y = U128.partialCmp x.toNat y.toNat := by
  simp [partialCmp, U128.partialCmp, cmp_spec]
/-- Kani constants hold `0` and `u128::MAX`. -/
theorem toNat_consts : ZERO.toNat = U128.ZERO ∧ MAX.toNat = U128.MAX := ⟨by decide, by decide⟩
/-- Kani `From<u64>` agrees with the meaning. -/
theorem fromU64_spec (v : BitVec 64) : (fromU64 v).toNat = U128.fromU64 v.toNat := U_prim_u64 v

end U128Kani

/-! ## The two `cfg` variants agree

`toKani` reads the deployed halves into the Kani newtype. Every method commutes with it, so
whatever Kani proves about a method of the newtype holds of the deployed `[u64; 2]` type. -/

/-- The Kani value the deployed halves stand for. -/
def I128Bpf.toKani (x : I128Bpf) : I128Kani := ⟨x.get⟩
/-- The Kani value the deployed halves stand for. -/
def U128Bpf.toKani (x : U128Bpf) : U128Kani := ⟨x.get⟩

namespace I128Bpf

/-- Reading the halves into the Kani newtype loses nothing and is one-to-one. -/
theorem toKani_injective {x y : I128Bpf} (h : x.toKani = y.toKani) : x = y := by
  have : x.get = y.get := congrArg I128Kani.val h
  rw [← new_get x, ← new_get y, this]
/-- Splitting into halves then reading as the Kani newtype is the Kani `new`. -/
@[simp] theorem toKani_new (v : BitVec 128) : (new v).toKani = I128Kani.new v := by
  simp [toKani, get_new, I128Kani.new]
/-- Storing an optional result then reading it as the Kani newtype is the Kani `new`. -/
private theorem map_toKani (o : Option (BitVec 128)) :
    (o.map new).map toKani = o.map I128Kani.new := by
  cases o <;> simp

/-- Deployed and Kani `checkedAdd` agree. -/
theorem agree_checkedAdd (x : I128Bpf) (r : BitVec 128) :
    (x.checkedAdd r).map toKani = x.toKani.checkedAdd r := by
  simp only [checkedAdd, I128Kani.checkedAdd, map_toKani]; rfl
/-- Deployed and Kani `checkedSub` agree. -/
theorem agree_checkedSub (x : I128Bpf) (r : BitVec 128) :
    (x.checkedSub r).map toKani = x.toKani.checkedSub r := by
  simp only [checkedSub, I128Kani.checkedSub, map_toKani]; rfl
/-- Deployed and Kani `checkedMul` agree. -/
theorem agree_checkedMul (x : I128Bpf) (r : BitVec 128) :
    (x.checkedMul r).map toKani = x.toKani.checkedMul r := by
  simp only [checkedMul, I128Kani.checkedMul, map_toKani]; rfl
/-- Deployed and Kani `checkedDiv` agree. -/
theorem agree_checkedDiv (x : I128Bpf) (r : BitVec 128) :
    (x.checkedDiv r).map toKani = x.toKani.checkedDiv r := by
  simp only [checkedDiv, I128Kani.checkedDiv, map_toKani]; rfl
/-- Deployed and Kani `saturatingAdd` agree. -/
theorem agree_saturatingAdd (x : I128Bpf) (r : BitVec 128) : (x.saturatingAdd r).toKani = x.toKani.saturatingAdd r := by
  simp [saturatingAdd, I128Kani.saturatingAdd, toKani, get_new, add, sub, I128Kani.add, I128Kani.sub]
/-- Deployed and Kani `saturatingSub` agree. -/
theorem agree_saturatingSub (x : I128Bpf) (r : BitVec 128) : (x.saturatingSub r).toKani = x.toKani.saturatingSub r := by
  simp [saturatingSub, I128Kani.saturatingSub, toKani, get_new, add, sub, I128Kani.add, I128Kani.sub]
/-- Deployed and Kani `wrappingAdd` agree. -/
theorem agree_wrappingAdd (x : I128Bpf) (r : BitVec 128) : (x.wrappingAdd r).toKani = x.toKani.wrappingAdd r := by
  simp [wrappingAdd, I128Kani.wrappingAdd, toKani, get_new, add, sub, I128Kani.add, I128Kani.sub]
/-- Deployed and Kani `add` agree. -/
theorem agree_add (x : I128Bpf) (r : BitVec 128) : (x.add r).toKani = x.toKani.add r := by
  simp [add, I128Kani.add, toKani, get_new, add, sub, I128Kani.add, I128Kani.sub]
/-- Deployed and Kani `sub` agree. -/
theorem agree_sub (x : I128Bpf) (r : BitVec 128) : (x.sub r).toKani = x.toKani.sub r := by
  simp [sub, I128Kani.sub, toKani, get_new, add, sub, I128Kani.add, I128Kani.sub]
/-- Deployed and Kani `addAssign` agree. -/
theorem agree_addAssign (x : I128Bpf) (r : BitVec 128) : (x.addAssign r).toKani = x.toKani.addAssign r := by
  simp [addAssign, I128Kani.addAssign, toKani, get_new, add, sub, I128Kani.add, I128Kani.sub]
/-- Deployed and Kani `subAssign` agree. -/
theorem agree_subAssign (x : I128Bpf) (r : BitVec 128) : (x.subAssign r).toKani = x.toKani.subAssign r := by
  simp [subAssign, I128Kani.subAssign, toKani, get_new, add, sub, I128Kani.add, I128Kani.sub]
/-- Deployed and Kani `saturatingAddI128` agree. -/
theorem agree_saturatingAddI128 (x r : I128Bpf) : (x.saturatingAddI128 r).toKani = x.toKani.saturatingAddI128 r.toKani := by
  simp [saturatingAddI128, I128Kani.saturatingAddI128, toKani, get_new]
/-- Deployed and Kani `saturatingSubI128` agree. -/
theorem agree_saturatingSubI128 (x r : I128Bpf) : (x.saturatingSubI128 r).toKani = x.toKani.saturatingSubI128 r.toKani := by
  simp [saturatingSubI128, I128Kani.saturatingSubI128, toKani, get_new]
/-- Deployed and Kani `addI128` agree. -/
theorem agree_addI128 (x r : I128Bpf) : (x.addI128 r).toKani = x.toKani.addI128 r.toKani := by
  simp [addI128, I128Kani.addI128, toKani, get_new]
/-- Deployed and Kani `subI128` agree. -/
theorem agree_subI128 (x r : I128Bpf) : (x.subI128 r).toKani = x.toKani.subI128 r.toKani := by
  simp [subI128, I128Kani.subI128, toKani, get_new]
/-- Deployed and Kani `abs` agree. -/
theorem agree_abs (x : I128Bpf) : x.abs.toKani = x.toKani.abs := by
  simp [abs, I128Kani.abs, toKani, get_new]
/-- Deployed and Kani `neg` agree. -/
theorem agree_neg (x : I128Bpf) : x.neg.toKani = x.toKani.neg := by
  simp [neg, I128Kani.neg, toKani, get_new]
/-- Deployed and Kani `unsigned_abs` agree. -/
theorem agree_unsignedAbs (x : I128Bpf) : x.unsignedAbs = x.toKani.unsignedAbs := rfl
/-- Deployed `is_zero` (two limb tests) and Kani `is_zero` (`self.0 == 0`) agree. -/
theorem agree_isZero (x : I128Bpf) : x.isZero = x.toKani.isZero := by
  rw [isZero_spec, I128Kani.isZero_spec]; rfl
/-- Deployed `is_negative` (sign of the high limb) and Kani `is_negative` agree. -/
theorem agree_isNegative (x : I128Bpf) : x.isNegative = x.toKani.isNegative := by
  rw [isNegative_spec, I128Kani.isNegative_spec]; rfl
/-- Deployed `is_positive` (`!is_zero && !is_negative`) and Kani `is_positive` (`> 0`) agree. -/
theorem agree_isPositive (x : I128Bpf) : x.isPositive = x.toKani.isPositive := by
  rw [isPositive_spec, I128Kani.isPositive_spec]; rfl
/-- Deployed and Kani `Ord` agree. -/
theorem agree_cmp (x y : I128Bpf) : x.cmp y = x.toKani.cmp y.toKani := rfl
/-- Deployed (limb-wise) and Kani (value) `PartialEq` agree. -/
theorem agree_eq (x y : I128Bpf) : x.eq y = x.toKani.eq y.toKani := by
  rw [eq_spec, I128Kani.eq_spec]; rfl
/-- Deployed and Kani constants, `new`, `set`, `From`, `Default`, `Debug`, `Display` agree. -/
theorem agree_misc (x : I128Bpf) (v : BitVec 128) (w : BitVec 64) :
    ZERO.toKani = I128Kani.ZERO ∧ MIN.toKani = I128Kani.MIN ∧ MAX.toKani = I128Kani.MAX ∧
    (new v).toKani = I128Kani.new v ∧ (x.set v).toKani = x.toKani.set v ∧
    (fromI128 v).toKani = I128Kani.fromI128 v ∧ (fromI64 w).toKani = I128Kani.fromI64 w ∧
    x.intoI128 = x.toKani.intoI128 ∧ default.toKani = I128Kani.default ∧
    x.debugFmt = x.toKani.debugFmt ∧ x.displayFmt = x.toKani.displayFmt := by
  refine ⟨by decide, by decide, by decide, toKani_new v, toKani_new v, toKani_new v,
    toKani_new _, rfl, by decide, rfl, rfl⟩

end I128Bpf

namespace U128Bpf

/-- Reading the halves into the Kani newtype is one-to-one. -/
theorem toKani_injective {x y : U128Bpf} (h : x.toKani = y.toKani) : x = y := by
  have : x.get = y.get := congrArg U128Kani.val h
  rw [← new_get x, ← new_get y, this]
/-- Splitting into halves then reading as the Kani newtype is the Kani `new`. -/
@[simp] theorem toKani_new (v : BitVec 128) : (new v).toKani = U128Kani.new v := by
  simp [toKani, get_new, U128Kani.new]
/-- Storing an optional result then reading it as the Kani newtype is the Kani `new`. -/
private theorem map_toKani (o : Option (BitVec 128)) :
    (o.map new).map toKani = o.map U128Kani.new := by
  cases o <;> simp

/-- Deployed and Kani `checkedAdd` agree. -/
theorem agree_checkedAdd (x : U128Bpf) (r : BitVec 128) :
    (x.checkedAdd r).map toKani = x.toKani.checkedAdd r := by
  simp only [checkedAdd, U128Kani.checkedAdd, map_toKani]; rfl
/-- Deployed and Kani `checkedSub` agree. -/
theorem agree_checkedSub (x : U128Bpf) (r : BitVec 128) :
    (x.checkedSub r).map toKani = x.toKani.checkedSub r := by
  simp only [checkedSub, U128Kani.checkedSub, map_toKani]; rfl
/-- Deployed and Kani `checkedMul` agree. -/
theorem agree_checkedMul (x : U128Bpf) (r : BitVec 128) :
    (x.checkedMul r).map toKani = x.toKani.checkedMul r := by
  simp only [checkedMul, U128Kani.checkedMul, map_toKani]; rfl
/-- Deployed and Kani `checkedDiv` agree. -/
theorem agree_checkedDiv (x : U128Bpf) (r : BitVec 128) :
    (x.checkedDiv r).map toKani = x.toKani.checkedDiv r := by
  simp only [checkedDiv, U128Kani.checkedDiv, map_toKani]; rfl
/-- Deployed and Kani `saturatingAdd` agree. -/
theorem agree_saturatingAdd (x : U128Bpf) (r : BitVec 128) : (x.saturatingAdd r).toKani = x.toKani.saturatingAdd r := by
  simp [saturatingAdd, U128Kani.saturatingAdd, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `saturatingSub` agree. -/
theorem agree_saturatingSub (x : U128Bpf) (r : BitVec 128) : (x.saturatingSub r).toKani = x.toKani.saturatingSub r := by
  simp [saturatingSub, U128Kani.saturatingSub, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `saturatingMul` agree. -/
theorem agree_saturatingMul (x : U128Bpf) (r : BitVec 128) : (x.saturatingMul r).toKani = x.toKani.saturatingMul r := by
  simp [saturatingMul, U128Kani.saturatingMul, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `wrappingAdd` agree. -/
theorem agree_wrappingAdd (x : U128Bpf) (r : BitVec 128) : (x.wrappingAdd r).toKani = x.toKani.wrappingAdd r := by
  simp [wrappingAdd, U128Kani.wrappingAdd, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `add` agree. -/
theorem agree_add (x : U128Bpf) (r : BitVec 128) : (x.add r).toKani = x.toKani.add r := by
  simp [add, U128Kani.add, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `sub` agree. -/
theorem agree_sub (x : U128Bpf) (r : BitVec 128) : (x.sub r).toKani = x.toKani.sub r := by
  simp [sub, U128Kani.sub, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `mul` agree. -/
theorem agree_mul (x : U128Bpf) (r : BitVec 128) : (x.mul r).toKani = x.toKani.mul r := by
  simp [mul, U128Kani.mul, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `addAssign` agree. -/
theorem agree_addAssign (x : U128Bpf) (r : BitVec 128) : (x.addAssign r).toKani = x.toKani.addAssign r := by
  simp [addAssign, U128Kani.addAssign, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `subAssign` agree. -/
theorem agree_subAssign (x : U128Bpf) (r : BitVec 128) : (x.subAssign r).toKani = x.toKani.subAssign r := by
  simp [subAssign, U128Kani.subAssign, toKani, get_new, add, sub, U128Kani.add, U128Kani.sub]
/-- Deployed and Kani `saturatingAddU128` agree. -/
theorem agree_saturatingAddU128 (x r : U128Bpf) : (x.saturatingAddU128 r).toKani = x.toKani.saturatingAddU128 r.toKani := by
  simp [saturatingAddU128, U128Kani.saturatingAddU128, toKani, get_new]
/-- Deployed and Kani `saturatingSubU128` agree. -/
theorem agree_saturatingSubU128 (x r : U128Bpf) : (x.saturatingSubU128 r).toKani = x.toKani.saturatingSubU128 r.toKani := by
  simp [saturatingSubU128, U128Kani.saturatingSubU128, toKani, get_new]
/-- Deployed and Kani `addU128` agree. -/
theorem agree_addU128 (x r : U128Bpf) : (x.addU128 r).toKani = x.toKani.addU128 r.toKani := by
  simp [addU128, U128Kani.addU128, toKani, get_new]
/-- Deployed and Kani `subU128` agree. -/
theorem agree_subU128 (x r : U128Bpf) : (x.subU128 r).toKani = x.toKani.subU128 r.toKani := by
  simp [subU128, U128Kani.subU128, toKani, get_new]
/-- Deployed and Kani `mulU128` agree. -/
theorem agree_mulU128 (x r : U128Bpf) : (x.mulU128 r).toKani = x.toKani.mulU128 r.toKani := by
  simp [mulU128, U128Kani.mulU128, toKani, get_new]
/-- Deployed and Kani `/` agree, including the panic. -/
theorem agree_div (x : U128Bpf) (r : BitVec 128) : (x.div r).map toKani = x.toKani.div r := by
  unfold div U128Kani.div; simp only [toKani]; generalize u128Div x.get r = e
  cases e <;> simp [Except.map, get_new, U128Kani.new]
/-- Deployed and Kani `/ U128` agree. -/
theorem agree_divU128 (x r : U128Bpf) : (x.divU128 r).map toKani = x.toKani.divU128 r.toKani := by
  unfold divU128 U128Kani.divU128; simp only [toKani]; generalize u128Div x.get r.get = e
  cases e <;> simp [Except.map, get_new, U128Kani.new]
/-- Deployed and Kani `max` agree. -/
theorem agree_max (x y : U128Bpf) : (x.max y).toKani = x.toKani.max y.toKani := by
  unfold max U128Kani.max toKani; split <;> simp_all
/-- Deployed and Kani `min` agree. -/
theorem agree_min (x y : U128Bpf) : (x.min y).toKani = x.toKani.min y.toKani := by
  unfold min U128Kani.min toKani; split <;> simp_all
/-- Deployed `is_zero` (two limb tests) and Kani `is_zero` agree. -/
theorem agree_isZero (x : U128Bpf) : x.isZero = x.toKani.isZero := by
  rw [isZero_spec, U128Kani.isZero_spec]; rfl
/-- Deployed and Kani `Ord` agree. -/
theorem agree_cmp (x y : U128Bpf) : x.cmp y = x.toKani.cmp y.toKani := rfl
/-- Deployed (limb-wise) and Kani `PartialEq` agree. -/
theorem agree_eq (x y : U128Bpf) : x.eq y = x.toKani.eq y.toKani := by
  rw [eq_spec, U128Kani.eq_spec]; rfl
/-- Deployed and Kani constants, `new`, `set`, `From`, `Default`, `Debug`, `Display` agree. -/
theorem agree_misc (x : U128Bpf) (v : BitVec 128) (w : BitVec 64) :
    ZERO.toKani = U128Kani.ZERO ∧ MAX.toKani = U128Kani.MAX ∧
    (new v).toKani = U128Kani.new v ∧ (x.set v).toKani = x.toKani.set v ∧
    (fromU128 v).toKani = U128Kani.fromU128 v ∧ (fromU64 w).toKani = U128Kani.fromU64 w ∧
    x.intoU128 = x.toKani.intoU128 ∧ default.toKani = U128Kani.default ∧
    x.debugFmt = x.toKani.debugFmt ∧ x.displayFmt = x.toKani.displayFmt := by
  refine ⟨by decide, by decide, toKani_new v, toKani_new v, toKani_new v,
    toKani_new _, rfl, by decide, rfl, rfl⟩

end U128Bpf

/-! ## What the wrappers guarantee about amounts -/

/-- A saturating signed result is exactly one of: the true value (when it fits), `MAX` (when
the true value is above), `MIN` (when it is below). Nothing else can be stored. -/
theorem I128.clamp_cases (z : Int) :
    (I128.clamp z = z ∧ I128.InRange z) ∨ (I128.clamp z = I128.MAX ∧ I128.MAX < z) ∨
    (I128.clamp z = I128.MIN ∧ z < I128.MIN) := by
  by_cases h1 : z < I128.MIN
  · exact Or.inr (Or.inr ⟨I128.clamp_of_lt h1, h1⟩)
  · by_cases h2 : I128.MAX < z
    · exact Or.inr (Or.inl ⟨I128.clamp_of_gt h2, h2⟩)
    · have h : I128.InRange z := ⟨Int.not_lt.mp h1, Int.not_lt.mp h2⟩
      exact Or.inl ⟨I128.clamp_of_inRange h, h⟩

/-- A wrapped signed result is an `i128`, and equals the true value whenever that fits. -/
theorem I128.wrap_inRange (z : Int) : I128.InRange (I128.wrap z) := by
  unfold I128.wrap I128.InRange I128.MIN I128.MAX; omega
/-- `wrapping_add` changes nothing when the true sum fits. -/
theorem I128.wrap_of_inRange {z : Int} (h : I128.InRange z) : I128.wrap z = z := by
  unfold I128.InRange I128.MIN I128.MAX at h; unfold I128.wrap; omega

namespace I128Bpf

/-- `checked_add` refuses exactly when the true sum is not an `i128`; otherwise it stores the
exact sum. A signed balance updated through it can neither wrap nor be clamped. -/
theorem checkedAdd_eq_none_iff (x : I128Bpf) (r : BitVec 128) :
    x.checkedAdd r = none ↔ ¬ I128.InRange (x.toInt + r.toInt) := by
  have h := checkedAdd_spec x r
  unfold I128.checkedAdd I128.checked at h
  by_cases hr : I128.InRange (x.toInt + r.toInt) <;> cases hc : x.checkedAdd r <;> simp_all
/-- `checked_sub` refuses exactly when the true difference is not an `i128`. -/
theorem checkedSub_eq_none_iff (x : I128Bpf) (r : BitVec 128) :
    x.checkedSub r = none ↔ ¬ I128.InRange (x.toInt - r.toInt) := by
  have h := checkedSub_spec x r
  unfold I128.checkedSub I128.checked at h
  by_cases hr : I128.InRange (x.toInt - r.toInt) <;> cases hc : x.checkedSub r <;> simp_all
/-- `checked_mul` refuses exactly when the true product is not an `i128`. -/
theorem checkedMul_eq_none_iff (x : I128Bpf) (r : BitVec 128) :
    x.checkedMul r = none ↔ ¬ I128.InRange (x.toInt * r.toInt) := by
  have h := checkedMul_spec x r
  unfold I128.checkedMul I128.checked at h
  by_cases hr : I128.InRange (x.toInt * r.toInt) <;> cases hc : x.checkedMul r <;> simp_all
/-- `checked_div` refuses exactly for a zero divisor and for `MIN / -1`, the only quotient
that leaves `i128`; every other quotient is returned exactly (rounded toward zero). -/
theorem checkedDiv_eq_none_iff (x : I128Bpf) (r : BitVec 128) :
    x.checkedDiv r = none ↔ r.toInt = 0 ∨ (x.toInt = I128.MIN ∧ r.toInt = -1) := by
  have h := checkedDiv_spec x r
  unfold I128.checkedDiv I128.checked at h
  by_cases h0 : r.toInt = 0
  · simp only [h0, ite_true] at h
    cases hc : x.checkedDiv r <;> simp_all
  · by_cases hx : x.toInt = I128.MIN ∧ r.toInt = -1
    · have hq : ¬ I128.InRange (x.toInt.tdiv r.toInt) := by
        rw [hx.1, hx.2]; simp [I128.InRange, I128.MIN, I128.MAX, Int.tdiv_neg, Int.tdiv_one]
      cases hc : x.checkedDiv r <;> simp_all
    · have hq := tdiv_inRange (toInt_inRange x) h0 hx
      cases hc : x.checkedDiv r <;> simp_all

/-- `saturating_add` (and the `+` operator) stores the exact sum when it fits, exactly `MAX`
when the sum is above, exactly `MIN` when below. -/
theorem saturatingAdd_cases (x : I128Bpf) (r : BitVec 128) :
    let s := x.toInt + r.toInt
    ((x.saturatingAdd r).toInt = s ∧ I128.InRange s) ∨
    ((x.saturatingAdd r).toInt = I128.MAX ∧ I128.MAX < s) ∨
    ((x.saturatingAdd r).toInt = I128.MIN ∧ s < I128.MIN) := by
  rw [saturatingAdd_spec]; exact I128.clamp_cases _
/-- `saturating_sub` (and the `-` operator) stores the exact difference when it fits, exactly
`MAX` when above, exactly `MIN` when below. -/
theorem saturatingSub_cases (x : I128Bpf) (r : BitVec 128) :
    let s := x.toInt - r.toInt
    ((x.saturatingSub r).toInt = s ∧ I128.InRange s) ∨
    ((x.saturatingSub r).toInt = I128.MAX ∧ I128.MAX < s) ∨
    ((x.saturatingSub r).toInt = I128.MIN ∧ s < I128.MIN) := by
  rw [saturatingSub_spec]; exact I128.clamp_cases _
/-- The `*` operator stores the exact product when it fits, exactly `MAX` when above, exactly
`MIN` when below. -/
theorem mul_cases (x : I128Bpf) (r : BitVec 128) :
    let s := x.toInt * r.toInt
    ((x.mul r).toInt = s ∧ I128.InRange s) ∨ ((x.mul r).toInt = I128.MAX ∧ I128.MAX < s) ∨
    ((x.mul r).toInt = I128.MIN ∧ s < I128.MIN) := by
  rw [mul_spec]; exact I128.clamp_cases _

/-- Negating the most negative amount gives `MAX`: a debt of `2^127` flips to a credit of
`2^127 - 1`, one unit short. Every other amount negates exactly. -/
theorem neg_MIN : MIN.neg = MAX := by
  rw [eq_iff_toInt_eq, neg_spec, toInt_MIN, toInt_MAX]; decide
/-- `abs(MIN)` is `MAX`, one unit short of the true magnitude. -/
theorem abs_MIN : MIN.abs = MAX := by
  rw [eq_iff_toInt_eq, abs_spec, toInt_MIN, toInt_MAX]; decide
/-- Away from `MIN`, unary `-` is exact. -/
theorem neg_exact (x : I128Bpf) (h : x ≠ MIN) : x.neg.toInt = -x.toInt := by
  rw [neg_spec]
  have hr := toInt_inRange x
  have hm : x.toInt ≠ I128.MIN := fun e => h (eq_iff_toInt_eq.mpr (e.trans toInt_MIN.symm))
  apply I128.clamp_of_inRange
  unfold I128.InRange I128.MIN I128.MAX at *; omega
/-- `unsigned_abs(MIN)` is exactly `2^127`: unlike `abs`, it loses nothing. -/
theorem unsignedAbs_MIN : MIN.unsignedAbs.toNat = 2 ^ 127 := by
  rw [unsignedAbs_spec, toInt_MIN]; decide
/-- The order on stored values is the order on the amounts they hold. -/
theorem cmp_eq_lt_iff (x y : I128Bpf) : x.cmp y = .lt ↔ x.toInt < y.toInt := by
  rw [cmp_spec]; exact Int.compare_eq_lt

end I128Bpf

namespace U128Bpf

/-- `checked_add` refuses exactly when the true sum exceeds `u128::MAX`. -/
theorem checkedAdd_eq_none_iff (x : U128Bpf) (r : BitVec 128) :
    x.checkedAdd r = none ↔ U128.MAX < x.toNat + r.toNat := by
  have h := checkedAdd_spec x r
  unfold U128.checkedAdd U128.checked U128.InRange at h
  by_cases hr : x.toNat + r.toNat ≤ U128.MAX <;> cases hc : x.checkedAdd r <;> simp_all <;> omega
/-- `checked_sub` refuses exactly when more is taken than the amount holds: no unsigned
balance can be driven below zero through it. -/
theorem checkedSub_eq_none_iff (x : U128Bpf) (r : BitVec 128) :
    x.checkedSub r = none ↔ x.toNat < r.toNat := by
  have h := checkedSub_spec x r
  unfold U128.checkedSub at h
  by_cases hr : r.toNat ≤ x.toNat <;> cases hc : x.checkedSub r <;> simp_all <;> omega
/-- `checked_mul` refuses exactly when the true product exceeds `u128::MAX`. -/
theorem checkedMul_eq_none_iff (x : U128Bpf) (r : BitVec 128) :
    x.checkedMul r = none ↔ U128.MAX < x.toNat * r.toNat := by
  have h := checkedMul_spec x r
  unfold U128.checkedMul U128.checked U128.InRange at h
  by_cases hr : x.toNat * r.toNat ≤ U128.MAX <;> cases hc : x.checkedMul r <;> simp_all <;> omega
/-- `checked_div` refuses exactly a zero divisor. -/
theorem checkedDiv_eq_none_iff (x : U128Bpf) (r : BitVec 128) :
    x.checkedDiv r = none ↔ r.toNat = 0 := by
  have h := checkedDiv_spec x r
  unfold U128.checkedDiv at h
  by_cases hr : r.toNat = 0 <;> cases hc : x.checkedDiv r <;> simp_all
/-- `/` panics exactly on a zero divisor. -/
theorem div_panics_iff (x : U128Bpf) (r : BitVec 128) :
    (∃ e, x.div r = .error e) ↔ r.toNat = 0 := by
  have h := div_spec x r
  unfold U128.div at h
  by_cases hr : r.toNat = 0 <;> cases hc : x.div r <;> simp_all [Except.map]
  exact ⟨.divideByZero, trivial⟩
/-- The `-` operator (and `saturating_sub`) takes more than the amount holds silently: the
result is `0`, not an error. Callers must compare first (as `close_account` does). -/
theorem sub_of_lt (x : U128Bpf) (r : BitVec 128) (h : x.toNat < r.toNat) : (x.sub r).toNat = 0 := by
  rw [sub_spec]; unfold U128.sub; omega
/-- The `+` operator (and `saturating_add`) stops at `u128::MAX`: an amount pushed past it
is silently capped. -/
theorem add_of_gt (x : U128Bpf) (r : BitVec 128) (h : U128.MAX < x.toNat + r.toNat) :
    (x.add r).toNat = U128.MAX := by
  rw [add_spec]; unfold U128.add; simp [Nat.not_le.mpr h]
/-- The property of Kani harness `saturating_arithmetic_prevents_overflow` (which only checks
the primitive `u128`), proved here for the deployed `U128` wrapper: a saturating credit never
lowers either amount, and a saturating debit never raises the balance. -/
theorem saturating_monotone (x : U128Bpf) (r : BitVec 128) :
    x.toNat ≤ (x.saturatingAdd r).toNat ∧ r.toNat ≤ (x.saturatingAdd r).toNat ∧
    (x.saturatingSub r).toNat ≤ x.toNat := by
  rw [saturatingAdd_spec, saturatingSub_spec]
  have hx := toNat_inRange x
  have hr : r.toNat ≤ U128.MAX := by have := r.isLt; unfold U128.MAX; omega
  unfold U128.saturatingAdd U128.saturatingSub U128.InRange at *
  by_cases h : x.toNat + r.toNat ≤ U128.MAX <;> simp [h] <;> omega
/-- The order on stored values is the order on the amounts they hold. -/
theorem cmp_eq_lt_iff (x y : U128Bpf) : x.cmp y = .lt ↔ x.toNat < y.toNat := by
  rw [cmp_spec]; exact Nat.compare_eq_lt

end U128Bpf
end ColadaEngine.Percolator
