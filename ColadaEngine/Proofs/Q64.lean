/-
  The Q64.64 price multiplication: exact floor and ceiling for every pair of `u128`, refused
  exactly when the result does not fit in `u128`; and the limb mirror agrees with the spec.
-/
import ColadaEngine.Spec.Q64
import ColadaEngine.Proofs.U256

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Proofs

open ColadaEngine.Limbs (U256)

private theorem prod_lt (l r : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128) : l * r < 2 ^ 256 := by
  have : l * r < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul'' hl hr
  simpa using this

private theorem hQ : Q64 = 2 ^ 64 := rfl

/-- `mul_q64_floor` returns exactly `⌊left·right / 2^64⌋` for every pair of non-zero `u128`
whenever that fits in `u128`, refuses with `InvalidNarrowing` exactly when it does not, and
refuses a zero operand with `ZeroPrice`. The 256-bit product itself never overflows.
`l`, `r` are bounded because they are Rust `u128`. -/
theorem mulQ64Floor_eq (l r : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128) :
    Spec.mulQ64Floor l r =
      if l = 0 ∨ r = 0 then .error .zeroPrice
      else if l * r / Q64 < 2 ^ 128 then .ok (l * r / Q64) else .error .invalidNarrowing := by
  unfold Spec.mulQ64Floor
  by_cases hz : l = 0 ∨ r = 0
  · rw [ite_eq_left hz, ite_eq_left hz]
  · rw [ite_eq_right hz, ite_eq_right hz, Spec.fromU128, checkedMulU128_eq,
      ite_eq_left (prod_lt l r hl hr), hQ]
    by_cases hv : l * r / 2 ^ 64 < 2 ^ 128
    · have : ¬ l * r / 2 ^ 64 ≥ 2 ^ 128 := by omega
      simp [bind, Except.bind, hv, this]
    · have : l * r / 2 ^ 64 ≥ 2 ^ 128 := by omega
      simp [bind, Except.bind, hv, this]

/-- `mul_q64_ceil` returns exactly `⌈left·right / 2^64⌉` for every pair of non-zero `u128`
whenever that fits in `u128`, refuses with `InvalidNarrowing` exactly when it does not, and
refuses a zero operand with `ZeroPrice`. Its checked `+1` never overflows.
`l`, `r` are bounded because they are Rust `u128`. -/
theorem mulQ64Ceil_eq (l r : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128) :
    Spec.mulQ64Ceil l r =
      if l = 0 ∨ r = 0 then .error .zeroPrice
      else if ceilDiv (l * r) Q64 < 2 ^ 128 then .ok (ceilDiv (l * r) Q64)
      else .error .invalidNarrowing := by
  unfold Spec.mulQ64Ceil
  by_cases hz : l = 0 ∨ r = 0
  · rw [ite_eq_left hz, ite_eq_left hz]
  · have hp := prod_lt l r hl hr
    have hc := ceilDiv_eq (l * r) Q64 (Nat.two_pow_pos 64)
    rw [ite_eq_right hz, ite_eq_right hz, Spec.fromU128, checkedMulU128_eq, ite_eq_left hp, hc, hQ]
    by_cases hm : l * r % 2 ^ 64 = 0
    · rw [ite_eq_left hm, Nat.add_zero]
      by_cases hv : l * r / 2 ^ 64 < 2 ^ 128
      · have : ¬ l * r / 2 ^ 64 ≥ 2 ^ 128 := by omega
        simp [bind, Except.bind, hv, this, hm]
      · have : l * r / 2 ^ 64 ≥ 2 ^ 128 := by omega
        simp [bind, Except.bind, hv, this, hm]
    · rw [ite_eq_right hm]
      have ha : l * r / 2 ^ 64 + 1 < 2 ^ 256 := by omega
      by_cases hv : l * r / 2 ^ 64 + 1 < 2 ^ 128
      · have : ¬ l * r / 2 ^ 64 + 1 ≥ 2 ^ 128 := by omega
        simp [bind, Except.bind, hv, this, hm, Spec.checkedAdd, ha]
      · have : l * r / 2 ^ 64 + 1 ≥ 2 ^ 128 := by omega
        simp [bind, Except.bind, hv, this, hm, Spec.checkedAdd, ha]

private theorem floor_val (l r f : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128)
    (hf : Spec.mulQ64Floor l r = .ok f) : f = l * r / Q64 := by
  rw [mulQ64Floor_eq l r hl hr] at hf
  by_cases hz : l = 0 ∨ r = 0
  · rw [ite_eq_left hz] at hf; cases hf
  rw [ite_eq_right hz] at hf
  by_cases hv : l * r / Q64 < 2 ^ 128
  · rw [ite_eq_left hv] at hf; cases hf; rfl
  · rw [ite_eq_right hv] at hf; cases hf

private theorem ceil_val (l r c : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128)
    (hc : Spec.mulQ64Ceil l r = .ok c) :
    c = l * r / Q64 + (if l * r % Q64 = 0 then 0 else 1) := by
  rw [mulQ64Ceil_eq l r hl hr] at hc
  rw [← ceilDiv_eq (l * r) Q64 (Nat.two_pow_pos 64)]
  by_cases hz : l = 0 ∨ r = 0
  · rw [ite_eq_left hz] at hc; cases hc
  rw [ite_eq_right hz] at hc
  by_cases hv : ceilDiv (l * r) Q64 < 2 ^ 128
  · rw [ite_eq_left hv] at hc; cases hc; rfl
  · rw [ite_eq_right hv] at hc; cases hc

private theorem bracket (P Q : Nat) (hQ : 0 < Q) :
    P / Q * Q ≤ P ∧ P < P / Q * Q + Q ∧
      P ≤ (P / Q + (if P % Q = 0 then 0 else 1)) * Q ∧
      (P / Q + (if P % Q = 0 then 0 else 1)) * Q < P + Q := by
  have hdm := Nat.div_add_mod P Q
  have hml := Nat.mod_lt P hQ
  rw [Nat.mul_comm] at hdm
  by_cases hm : P % Q = 0
  · rw [ite_eq_left hm, Nat.add_zero]; omega
  · rw [ite_eq_right hm, Nat.add_mul, Nat.one_mul]; omega

/-- The floor never credits more than the exact product and the ceiling never charges less:
`floor·2^64 ≤ left·right < floor·2^64 + 2^64` and `left·right ≤ ceil·2^64 < left·right + 2^64`. -/
theorem mulQ64_brackets_exact (l r f c : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128)
    (hf : Spec.mulQ64Floor l r = .ok f) (hc : Spec.mulQ64Ceil l r = .ok c) :
    f * Q64 ≤ l * r ∧ l * r < f * Q64 + Q64 ∧ l * r ≤ c * Q64 ∧ c * Q64 < l * r + Q64 := by
  rw [floor_val l r f hl hr hf, ceil_val l r c hl hr hc]
  exact bracket (l * r) Q64 (Nat.two_pow_pos 64)

/-- When both succeed, the ceiling is the floor or the floor plus one unit (`2^-64`): rounding
up never costs more than one unit of the last place. -/
theorem mulQ64_floor_le_ceil (l r f c : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128)
    (hf : Spec.mulQ64Floor l r = .ok f) (hc : Spec.mulQ64Ceil l r = .ok c) :
    f ≤ c ∧ c ≤ f + 1 := by
  rw [floor_val l r f hl hr hf, ceil_val l r c hl hr hc]
  split <;> omega

/-- When both succeed, floor and ceiling agree exactly when the product is a whole multiple of
`2^64` (no dust is dropped); otherwise the ceiling is one unit above. -/
theorem mulQ64_ceil_eq_floor_iff (l r f c : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128)
    (hf : Spec.mulQ64Floor l r = .ok f) (hc : Spec.mulQ64Ceil l r = .ok c) :
    c = f ↔ l * r % Q64 = 0 := by
  rw [floor_val l r f hl hr hf, ceil_val l r c hl hr hc]
  split <;> simp_all

/-- If the rounded-up product fits in `u128`, so does the rounded-down one (the floor is never
refused when the ceiling is accepted). -/
theorem mulQ64_ceil_ok_floor_ok (l r c : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128)
    (hc : Spec.mulQ64Ceil l r = .ok c) : ∃ f, Spec.mulQ64Floor l r = .ok f := by
  have hcv := ceil_val l r c hl hr hc
  rw [mulQ64Ceil_eq l r hl hr] at hc
  rw [mulQ64Floor_eq l r hl hr]
  have hz : ¬ (l = 0 ∨ r = 0) := by intro h; rw [ite_eq_left h] at hc; cases hc
  rw [ite_eq_right hz] at hc ⊢
  by_cases hv : ceilDiv (l * r) Q64 < 2 ^ 128
  · rw [ite_eq_left hv] at hc
    cases hc
    have : l * r / Q64 < 2 ^ 128 := by
      have : l * r / Q64 ≤ ceilDiv (l * r) Q64 := by rw [hcv]; exact Nat.le_add_right _ _
      omega
    exact ⟨_, ite_eq_left this⟩
  · rw [ite_eq_right hv] at hc; cases hc

/-- The converse fails at the edge, as the Rust harness `q64_narrowing_boundary_floor_ceil_split`
pins: `(2^96 − 1)·(2^96 + 1) = 2^192 − 1`, whose floor is `u128::MAX` while its ceiling `2^128`
is refused. -/
theorem mulQ64_boundary_floor_ok_ceil_refused :
    Spec.mulQ64Floor (2 ^ 96 - 1) (2 ^ 96 + 1) = .ok (2 ^ 128 - 1) ∧
      Spec.mulQ64Ceil (2 ^ 96 - 1) (2 ^ 96 + 1) = .error .invalidNarrowing := by
  constructor <;> rfl

/-! ### Limb mirror -/

private theorem bne0' (x : UInt64) : (x != 0) = !decide (x.toNat = 0) := by
  by_cases h : x.toNat = 0
  · have : x = 0 := UInt64.toNat_inj.mp (by simp [h])
    simp [this]
  · have : x ≠ 0 := fun e => h (by simp [e])
    simp [this, h]

private theorem prod_limbs (l r : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128) :
    ∃ p : U256, (U256.fromU128 l).checkedMulU128 r = .ok p ∧ p.toNat = l * r := by
  have h := checkedMulU128_refines (U256.fromU128 l) r hr
  rw [fromU128_refines l hl, Spec.fromU128, checkedMulU128_eq, ite_eq_left (prod_lt l r hl hr)] at h
  cases hm : (U256.fromU128 l).checkedMulU128 r with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p, rfl, by injection h⟩

private theorem join (a b : UInt64) :
    a.toNat ||| (b.toNat <<< 64) = a.toNat + 2 ^ 64 * b.toNat := by
  rw [Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt a.toNat_lt]
  omega

/-- The limb-for-limb `mul_q64_floor` returns exactly what the specification says, value and
error, for every pair of `u128`. -/
theorem mulQ64Floor_refines (l r : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128) :
    Limbs.mulQ64Floor l r = Spec.mulQ64Floor l r := by
  by_cases hz : l = 0 ∨ r = 0
  · unfold Limbs.mulQ64Floor Spec.mulQ64Floor; rw [ite_eq_left hz, ite_eq_left hz]
  obtain ⟨p, hp, hpv⟩ := prod_limbs l r hl hr
  unfold Limbs.mulQ64Floor Spec.mulQ64Floor
  rw [ite_eq_right hz, ite_eq_right hz, hp, Spec.fromU128, checkedMulU128_eq,
    ite_eq_left (prod_lt l r hl hr)]
  simp only [bind, Except.bind, bne0', join]
  have := p.l0.toNat_lt; have := p.l1.toNat_lt; have := p.l2.toNat_lt; have := p.l3.toNat_lt
  simp only [U256.toNat] at hpv
  by_cases h3 : p.l3.toNat = 0
  · have hv : ¬ l * r / 2 ^ 64 ≥ 2 ^ 128 := by omega
    simp only [h3, decide_true, Bool.not_true, UInt64.toNat_zero, Bool.or_self,
      Bool.false_eq_true, ite_false, hv]
    congr 1; omega
  · have hv : l * r / 2 ^ 64 ≥ 2 ^ 128 := by omega
    simp only [h3, decide_false, Bool.not_false, Bool.true_or, ite_true, hv]

/-- The limb-for-limb `mul_q64_ceil` returns exactly what the specification says, value and
error, for every pair of `u128`. -/
theorem mulQ64Ceil_refines (l r : Nat) (hl : l < 2 ^ 128) (hr : r < 2 ^ 128) :
    Limbs.mulQ64Ceil l r = Spec.mulQ64Ceil l r := by
  by_cases hz : l = 0 ∨ r = 0
  · unfold Limbs.mulQ64Ceil Spec.mulQ64Ceil; rw [ite_eq_left hz, ite_eq_left hz]
  obtain ⟨p, hp, hpv⟩ := prod_limbs l r hl hr
  unfold Limbs.mulQ64Ceil Spec.mulQ64Ceil
  rw [ite_eq_right hz, ite_eq_right hz, hp, Spec.fromU128, checkedMulU128_eq,
    ite_eq_left (prod_lt l r hl hr)]
  simp only [bind, Except.bind]
  have := p.l0.toNat_lt; have := p.l1.toNat_lt; have := p.l2.toNat_lt; have := p.l3.toNat_lt
  simp only [U256.toNat] at hpv
  have hv0 : (⟨p.l1, p.l2, p.l3, 0⟩ : U256).toNat = l * r / 2 ^ 64 := by
    simp only [U256.toNat, UInt64.toNat_zero]; omega
  by_cases h0 : p.l0.toNat = 0
  · have hm : ¬ l * r % 2 ^ 64 ≠ 0 := by omega
    simp only [bne0', h0, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, hm, join]
    by_cases h3 : p.l3.toNat = 0
    · have hv : ¬ l * r / 2 ^ 64 ≥ 2 ^ 128 := by omega
      simp only [h3, decide_true, Bool.not_true, UInt64.toNat_zero, Bool.or_self,
        Bool.false_eq_true, ite_false, hv]
      congr 1; omega
    · have hv : l * r / 2 ^ 64 ≥ 2 ^ 128 := by omega
      simp only [h3, decide_false, Bool.not_false, Bool.true_or, ite_true, hv]
  · have hm : l * r % 2 ^ 64 ≠ 0 := by omega
    have hadd := checkedAdd_refines ⟨p.l1, p.l2, p.l3, 0⟩ U256.ONE
    rw [hv0, show U256.ONE.toNat = 1 from rfl, Spec.checkedAdd, ite_eq_left (by omega)] at hadd
    obtain ⟨w, hw, hwv⟩ : ∃ w, (U256.checkedAdd ⟨p.l1, p.l2, p.l3, 0⟩ U256.ONE) = .ok w ∧
        w.toNat = l * r / 2 ^ 64 + 1 := by
      cases hq : U256.checkedAdd ⟨p.l1, p.l2, p.l3, 0⟩ U256.ONE with
      | error e => rw [hq] at hadd; cases hadd
      | ok w => rw [hq] at hadd; exact ⟨w, rfl, by injection hadd⟩
    simp only [bne0', h0, decide_false, Bool.not_false, ite_true, hm, hw, Spec.checkedAdd,
      ne_eq, not_false_eq_true]
    rw [ite_eq_left (show l * r / 2 ^ 64 + 1 < 2 ^ 256 by omega)]
    simp only [bind, Except.bind, join]
    have := w.l0.toNat_lt; have := w.l1.toNat_lt; have := w.l2.toNat_lt; have := w.l3.toNat_lt
    simp only [U256.toNat] at hwv
    by_cases h23 : w.l2.toNat = 0 ∧ w.l3.toNat = 0
    · have hv : ¬ l * r / 2 ^ 64 + 1 ≥ 2 ^ 128 := by omega
      simp only [h23.1, h23.2, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ite_false, hv]
      congr 1; omega
    · have hv : l * r / 2 ^ 64 + 1 ≥ 2 ^ 128 := by omega
      have hb : ((!decide (w.l2.toNat = 0)) || !decide (w.l3.toNat = 0)) = true := by
        by_cases a : w.l2.toNat = 0 <;> by_cases b : w.l3.toNat = 0 <;> simp_all
      simp only [hb, ite_true, hv]

end ColadaEngine.Proofs
