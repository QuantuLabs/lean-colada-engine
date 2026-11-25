import ColadaEngine.Percolator.I128Limbs

/-!
# The deployed limbs and the Kani newtypes compute exactly what `I128.lean` says

For every method of `I128` / `U128` in `percolator/src/i128.rs`:
* the deployed `[u64; 2]` version (`I128Bpf`, `U128Bpf`), read through `toInt` / `toNat`,
  returns the meaning of `I128.lean`;
* the Kani newtype version (`I128Kani`, `U128Kani`) returns the same meaning;
* hence the two `cfg` variants agree, and a property Kani proved on the newtype carries over
  to the deployed type for these methods.

No `bv_decide`, `native_decide` or `decide` on large terms is used: every proof is by core
`BitVec` / `Int` / `Nat` lemmas, `simp` and `omega`.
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

theorem I128.clamp_of_inRange {z : Int} (h : I128.InRange z) : I128.clamp z = z := by
  simp only [I128.InRange, I128.clamp, I128.MIN, I128.MAX] at *
  by_cases h1 : z < -2 ^ 127 <;> by_cases h2 : 2 ^ 127 - 1 < z <;> simp [h1, h2] <;> omega
theorem I128.clamp_of_lt {z : Int} (h : z < I128.MIN) : I128.clamp z = I128.MIN := by
  simp only [I128.clamp, I128.MIN, I128.MAX] at *
  by_cases h1 : z < -2 ^ 127 <;> by_cases h2 : 2 ^ 127 - 1 < z <;> simp [h1, h2] <;> omega
theorem I128.clamp_of_gt {z : Int} (h : I128.MAX < z) : I128.clamp z = I128.MAX := by
  simp only [I128.clamp, I128.MIN, I128.MAX] at *
  by_cases h1 : z < -2 ^ 127 <;> by_cases h2 : 2 ^ 127 - 1 < z <;> simp [h1, h2] <;> omega

theorem bmod128_of_inRange {z : Int} (h : I128.InRange z) : z.bmod (2 ^ 128) = z := by
  unfold I128.InRange I128.MIN I128.MAX at h
  apply Int.bmod_eq_of_le <;> simp <;> omega

theorem bv_toInt_inRange (a : BitVec 128) : I128.InRange a.toInt := by
  have h1 := BitVec.le_toInt a
  have h2 := @BitVec.toInt_lt 128 a
  unfold I128.InRange I128.MIN I128.MAX
  simp at h1 h2
  omega

theorem noOverflow {z : Int} (h : I128.InRange z) :
    (decide (z ≥ 2 ^ (128 - 1)) || decide (z < -2 ^ (128 - 1))) = false := by
  unfold I128.InRange I128.MIN I128.MAX at h; simp; omega
theorem overflow {z : Int} (h : ¬ I128.InRange z) :
    (decide (z ≥ 2 ^ (128 - 1)) || decide (z < -2 ^ (128 - 1))) = true := by
  unfold I128.InRange I128.MIN I128.MAX at h; simp; omega

theorem map_checked (z : Int) (r : BitVec 128) (hr : r.toInt = z.bmod (2 ^ 128)) :
    (if (decide (z ≥ 2 ^ (128 - 1)) || decide (z < -2 ^ (128 - 1))) = true then none
      else some r).map BitVec.toInt = I128.checked z := by
  unfold I128.checked
  by_cases h : I128.InRange z
  · rw [noOverflow h]; simp [h, hr, bmod128_of_inRange h]
  · rw [overflow h]; simp [h]

theorem prim_checkedAdd (a b : BitVec 128) :
    (i128CheckedAdd a b).map BitVec.toInt = I128.checked (a.toInt + b.toInt) :=
  map_checked _ _ (BitVec.toInt_add a b)
theorem prim_checkedSub (a b : BitVec 128) :
    (i128CheckedSub a b).map BitVec.toInt = I128.checked (a.toInt - b.toInt) :=
  map_checked _ _ BitVec.toInt_sub
theorem prim_checkedMul (a b : BitVec 128) :
    (i128CheckedMul a b).map BitVec.toInt = I128.checked (a.toInt * b.toInt) :=
  map_checked _ _ (BitVec.toInt_mul a b)

theorem toInt_i128Min : i128Min.toInt = I128.MIN := by
  simp [i128Min, BitVec.toInt_intMin, I128.MIN]
theorem toInt_i128Max : i128Max.toInt = I128.MAX := by
  simp [i128Max, BitVec.toInt_intMax, I128.MAX]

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

theorem prim_saturatingNeg (a : BitVec 128) :
    (i128SaturatingNeg a).toInt = I128.clamp (-a.toInt) := by
  unfold i128SaturatingNeg; rw [prim_saturatingSub]; simp

theorem prim_saturatingAbs (a : BitVec 128) :
    (i128SaturatingAbs a).toInt = I128.clamp (a.toInt.natAbs : Int) := by
  unfold i128SaturatingAbs i128IsNeg
  by_cases hn : a.toInt < 0
  · simp only [hn, decide_true, if_true, prim_saturatingNeg]; congr 1; omega
  · have ha := bv_toInt_inRange a
    have hr : I128.InRange (a.toInt.natAbs : Int) := by unfold I128.InRange at *; omega
    simp only [hn, decide_false]; rw [I128.clamp_of_inRange hr]; simp; omega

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
theorem prim_unsignedAbs (a : BitVec 128) : (i128UnsignedAbs a).toNat = a.toInt.natAbs := by
  unfold i128UnsignedAbs i128IsNeg
  have hc := BitVec.toInt_eq_toNat_cond a
  have hl := a.isLt
  by_cases hn : a.toInt < 0
  · simp only [hn, decide_true, if_true, BitVec.toNat_neg]
    split at hc <;> simp at * <;> omega
  · simp only [hn, decide_false]
    split at hc <;> simp at * <;> omega
theorem prim_wrappingAdd (a b : BitVec 128) :
    (i128WrappingAdd a b).toInt = I128.wrap (a.toInt + b.toInt) := by
  unfold i128WrappingAdd I128.wrap; rw [BitVec.toInt_add]; simp only [Int.bmod_def]; split <;> omega
theorem prim_i64 (v : BitVec 64) : (i64AsI128 v).toInt = v.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

/-- limb predicates -/
theorem msb_get (x : I128Bpf) : x.get.msb = x.hi.toBitVec.msb := by
  simp [BitVec.msb_eq_getLsbD_last, I128Bpf.get, u64As128, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]

theorem isNegative_eq (x : I128Bpf) : x.isNegative = decide (x.get.toInt < 0) := by
  unfold I128Bpf.isNegative
  rw [← BitVec.msb_eq_toInt, ← BitVec.msb_eq_toInt, msb_get]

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
theorem U_prim_checkedAdd (a b : BitVec 128) :
    (u128CheckedAdd a b).map BitVec.toNat = U128.checkedAdd a.toNat b.toNat :=
  U_map_checked _ _ (BitVec.toNat_add a b)
theorem U_prim_checkedMul (a b : BitVec 128) :
    (u128CheckedMul a b).map BitVec.toNat = U128.checkedMul a.toNat b.toNat :=
  U_map_checked _ _ (BitVec.toNat_mul a b)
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
theorem U_prim_checkedDiv (a b : BitVec 128) :
    (u128CheckedDiv a b).map BitVec.toNat = U128.checkedDiv a.toNat b.toNat := by
  unfold u128CheckedDiv U128.checkedDiv
  by_cases h : b = 0
  · subst h; simp
  · have : b.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    have hb : (b == 0) = false := by simpa using h
    simp only [hb, this, Bool.false_eq_true, ite_false, Option.map_some, BitVec.toNat_udiv]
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
theorem U_prim_saturatingSub (a b : BitVec 128) :
    (u128SaturatingSub a b).toNat = U128.saturatingSub a.toNat b.toNat := by
  unfold u128SaturatingSub U128.saturatingSub
  have h := U_prim_checkedSub a b
  unfold U128.checkedSub at h
  cases hc : u128CheckedSub a b with
  | none => rw [hc] at h; simp at h; simp; omega
  | some r => rw [hc] at h; simp at h; simp; omega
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
theorem U_prim_wrappingAdd (a b : BitVec 128) :
    (u128WrappingAdd a b).toNat = U128.wrappingAdd a.toNat b.toNat := by
  simp [u128WrappingAdd, U128.wrappingAdd, BitVec.toNat_add]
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
theorem U_prim_u64 (v : BitVec 64) : (u64AsU128 v).toNat = v.toNat := by
  simp [u64AsU128]; have := v.isLt; omega

/-! ## The deployed `I128` (`[u64; 2]`) computes the meaning -/
namespace I128Bpf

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
end ColadaEngine.Percolator
