/-
  Refinement: the limb-for-limb mirror of `U256` (`ColadaEngine.Limbs`) returns exactly what
  the `Nat` specification (`ColadaEngine.Spec`) says, value and error, for every input.
-/
import ColadaEngine.Spec.U256
import ColadaEngine.Limbs.U256

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Proofs

open ColadaEngine.Limbs (U256)

/-! ### Helpers -/

private theorem lt64 (x : UInt64) : x.toNat < 2 ^ 64 := x.toNat_lt

/-- Every limb value is a 256-bit amount. -/
theorem U256.toNat_lt (x : U256) : x.toNat < 2 ^ 256 := by
  have := lt64 x.l0; have := lt64 x.l1; have := lt64 x.l2; have := lt64 x.l3
  simp only [U256.toNat]; omega

private theorem toNat_ofNat_eq (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

private theorem u64_eq_zero_iff (x : UInt64) : x = 0 ↔ x.toNat = 0 := by
  constructor
  · intro h; simp [h]
  · intro h; exact UInt64.toNat_inj.mp (by simp [h])

private theorem bne0 (x : UInt64) : (x != 0) = !decide (x.toNat = 0) := by
  by_cases h : x.toNat = 0
  · have : x = 0 := (u64_eq_zero_iff x).2 h
    simp [this]
  · have : x ≠ 0 := fun e => h ((u64_eq_zero_iff x).1 e)
    simp [this, h]

private theorem map_error {α β ε : Type} (f : α → β) (e : ε) :
    Except.map f (.error e : Except ε α) = .error e := rfl

private theorem map_ok {α β ε : Type} (f : α → β) (a : α) :
    Except.map f (.ok a : Except ε α) = .ok (f a) := rfl

/-- Binding through a refinement: if `m` refines `m'` and `f` refines `g`, then `m >>= f`
refines `m' >>= g`. -/
private theorem map_bind {α β : Type} {ε : Type} {σ τ : Type}
    (abs₁ : α → σ) (abs₂ : β → τ)
    (m : Except ε α) (m' : Except ε σ) (f : α → Except ε β) (g : σ → Except ε τ)
    (hm : m.map abs₁ = m') (hf : ∀ a, (f a).map abs₂ = g (abs₁ a)) :
    (m >>= f).map abs₂ = m' >>= g := by
  cases m with
  | error e => subst hm; rfl
  | ok a => subst hm; exact hf a

/-! ### Constructors and narrowing -/

/-- Widening a `u64` amount never changes its value. -/
theorem fromU64_refines (v : UInt64) :
    (U256.fromU64 v).toNat = Spec.fromU64 v.toNat := by
  simp [U256.fromU64, U256.toNat, Spec.fromU64]

/-- Widening a `u128` amount or price never changes its value (`value` is a Rust `u128`). -/
theorem fromU128_refines (v : Nat) (hv : v < 2 ^ 128) :
    (U256.fromU128 v).toNat = Spec.fromU128 v := by
  simp only [U256.fromU128, U256.toNat, toNat_ofNat_eq, Nat.shiftRight_eq_div_pow,
    Spec.fromU128]
  simp; omega

/-- Building a wide amount from four limbs gives the number they spell. -/
theorem fromLimbsLe_refines (a b c d : UInt64) :
    (U256.fromLimbsLe a b c d).toNat = Spec.fromLimbsLe a.toNat b.toNat c.toNat d.toNat := by
  simp [U256.fromLimbsLe, U256.toNat, Spec.fromLimbsLe]

/-- Narrowing to `u64` succeeds exactly when the amount is below `2^64`, and then keeps it. -/
theorem tryU64_refines (x : U256) :
    (U256.tryU64 x).map UInt64.toNat = Spec.tryU64 x.toNat := by
  have := lt64 x.l0; have := lt64 x.l1; have := lt64 x.l2; have := lt64 x.l3
  unfold U256.tryU64 Spec.tryU64
  simp only [bne0]
  split
  · next h =>
    simp at h
    have : ¬ x.toNat < 2 ^ 64 := by simp only [U256.toNat]; omega
    simp [this, map_error]
  · next h =>
    simp at h
    have : x.toNat < 2 ^ 64 := by simp only [U256.toNat]; omega
    simp only [this, ite_true, map_ok]; congr 1; simp only [U256.toNat]; omega

/-! ### Comparison -/

private theorem cmpStep_eq (a b : UInt64) (lower : Ordering) :
    U256.cmpStep a b lower =
      if a.toNat < b.toNat then .lt else if a.toNat = b.toNat then lower else .gt := by
  unfold U256.cmpStep
  by_cases h1 : a < b
  · have : a.toNat < b.toNat := h1
    rw [ite_eq_left this]; simp [compare, compareOfLessAndEq, h1]
  · by_cases h2 : a = b
    · subst h2; simp [compare, compareOfLessAndEq]
    · have h3 : ¬ a.toNat < b.toNat := h1
      have h4 : a.toNat ≠ b.toNat := fun h => h2 (UInt64.toNat_inj.mp h)
      simp [compare, compareOfLessAndEq, h1, h2, h3, h4]

/-- Comparing two wide amounts limb by limb orders them exactly by value. -/
theorem compare_refines (x y : U256) :
    U256.compare x y = Spec.compare x.toNat y.toNat := by
  have := lt64 x.l0; have := lt64 x.l1; have := lt64 x.l2; have := lt64 x.l3
  have := lt64 y.l0; have := lt64 y.l1; have := lt64 y.l2; have := lt64 y.l3
  simp only [U256.compare, cmpStep_eq, Spec.compare]
  have e : ∀ z : U256, z.toNat =
      z.l0.toNat + 2 ^ 64 * z.l1.toNat + 2 ^ 128 * z.l2.toNat + 2 ^ 192 * z.l3.toNat :=
    fun _ => rfl
  rw [e x, e y]
  by_cases a3 : x.l3.toNat < y.l3.toNat
  · have : x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat <
        y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
      omega
    rw [ite_eq_left this]; simp [a3]
  by_cases b3 : x.l3.toNat = y.l3.toNat
  · by_cases a2 : x.l2.toNat < y.l2.toNat
    · have : x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat <
          y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
        omega
      rw [ite_eq_left this]; simp [a3, b3, a2]
    by_cases b2 : x.l2.toNat = y.l2.toNat
    · by_cases a1 : x.l1.toNat < y.l1.toNat
      · have : x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat <
            y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
          omega
        rw [ite_eq_left this]; simp [a3, b3, a2, b2, a1]
      by_cases b1 : x.l1.toNat = y.l1.toNat
      · by_cases a0 : x.l0.toNat < y.l0.toNat
        · have : x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat <
              y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
            omega
          rw [ite_eq_left this]; simp [a3, b3, a2, b2, a1, b1, a0]
        by_cases b0 : x.l0.toNat = y.l0.toNat
        · have : x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat =
              y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
            omega
          rw [ite_eq_right (by omega), ite_eq_left this]; simp [a3, b3, a2, b2, a1, b1, a0, b0]
        · have : ¬ x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat <
              y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
            omega
          have h' : ¬ x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat
              = y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
            omega
          rw [ite_eq_right this, ite_eq_right h']; simp [a3, b3, a2, b2, a1, b1, a0, b0]
      · have : ¬ x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat <
            y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
          omega
        have h' : ¬ x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat
            = y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
          omega
        rw [ite_eq_right this, ite_eq_right h']; simp [a3, b3, a2, b2, a1, b1]
    · have : ¬ x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat <
          y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
        omega
      have h' : ¬ x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat
          = y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
        omega
      rw [ite_eq_right this, ite_eq_right h']; simp [a3, b3, a2, b2]
  · have : ¬ x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat <
        y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
      omega
    have h' : ¬ x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat
        = y.l0.toNat + 2 ^ 64 * y.l1.toNat + 2 ^ 128 * y.l2.toNat + 2 ^ 192 * y.l3.toNat := by
      omega
    rw [ite_eq_right this, ite_eq_right h']; simp [a3, b3]

/-! ### Addition, subtraction, multiplication by a limb, shift by a limb -/

private theorem addStep_spec (a b : UInt64) (c : Nat) :
    (U256.addStep a b c).1.toNat + 2 ^ 64 * (U256.addStep a b c).2 = a.toNat + b.toNat + c := by
  simp only [U256.addStep, toNat_ofNat_eq, Nat.shiftRight_eq_div_pow]; omega

private theorem addStep_carry (a b : UInt64) (c : Nat) (hc : c ≤ 1) :
    (U256.addStep a b c).2 ≤ 1 := by
  have := lt64 a; have := lt64 b
  simp only [U256.addStep, Nat.shiftRight_eq_div_pow]; omega

/-- A wide sum is computed exactly, and refused (`U256Overflow`) exactly when it reaches
`2^256`. -/
theorem checkedAdd_refines (x y : U256) :
    (U256.checkedAdd x y).map U256.toNat = Spec.checkedAdd x.toNat y.toNat := by
  have := lt64 x.l0; have := lt64 x.l1; have := lt64 x.l2; have := lt64 x.l3
  have := lt64 y.l0; have := lt64 y.l1; have := lt64 y.l2; have := lt64 y.l3
  simp only [U256.checkedAdd, Spec.checkedAdd, bne0]
  have e0 := addStep_spec x.l0 y.l0 0
  have c0 := addStep_carry x.l0 y.l0 0 (by omega)
  have e1 := addStep_spec x.l1 y.l1 (U256.addStep x.l0 y.l0 0).2
  have c1 := addStep_carry x.l1 y.l1 _ c0
  have e2 := addStep_spec x.l2 y.l2 (U256.addStep x.l1 y.l1 (U256.addStep x.l0 y.l0 0).2).2
  have c2 := addStep_carry x.l2 y.l2 _ c1
  have e3 := addStep_spec x.l3 y.l3
    (U256.addStep x.l2 y.l2 (U256.addStep x.l1 y.l1 (U256.addStep x.l0 y.l0 0).2).2).2
  have := lt64 (U256.addStep x.l0 y.l0 0).1
  have := lt64 (U256.addStep x.l1 y.l1 (U256.addStep x.l0 y.l0 0).2).1
  have := lt64 (U256.addStep x.l2 y.l2 (U256.addStep x.l1 y.l1 (U256.addStep x.l0 y.l0 0).2).2).1
  have := lt64 (U256.addStep x.l3 y.l3 (U256.addStep x.l2 y.l2 (U256.addStep x.l1 y.l1
    (U256.addStep x.l0 y.l0 0).2).2).2).1
  split
  · next h =>
    have h' : ¬ x.toNat + y.toNat < 2 ^ 256 := by
      simp only [U256.toNat]; simp at h; omega
    rw [ite_eq_right h']; rfl
  · next h =>
    have h' : x.toNat + y.toNat < 2 ^ 256 := by
      simp only [U256.toNat]; simp at h; omega
    rw [ite_eq_left h', map_ok]; congr 1
    simp at h; simp only [U256.toNat] at h' ⊢; omega

private theorem subStep_spec (a b : UInt64) (c : Nat) (hc : c ≤ 1) :
    (U256.subStep a b c).1.toNat + b.toNat + c = a.toNat + 2 ^ 64 * (U256.subStep a b c).2 ∧
      (U256.subStep a b c).2 ≤ 1 := by
  have := lt64 a; have := lt64 b
  simp only [U256.subStep]
  by_cases h : a.toNat ≥ b.toNat + c
  · rw [ite_eq_left h]; simp only [toNat_ofNat_eq]; omega
  · rw [ite_eq_right h]; simp only [toNat_ofNat_eq]; omega

/-- A wide difference is computed exactly, and refused (`U256Underflow`) exactly when it would
be negative. -/
theorem checkedSub_refines (x y : U256) :
    (U256.checkedSub x y).map U256.toNat = Spec.checkedSub x.toNat y.toNat := by
  have := lt64 x.l0; have := lt64 x.l1; have := lt64 x.l2; have := lt64 x.l3
  have := lt64 y.l0; have := lt64 y.l1; have := lt64 y.l2; have := lt64 y.l3
  simp only [U256.checkedSub, Spec.checkedSub, bne0]
  have e0 := subStep_spec x.l0 y.l0 0 (by omega)
  have e1 := subStep_spec x.l1 y.l1 _ e0.2
  have e2 := subStep_spec x.l2 y.l2 _ e1.2
  have e3 := subStep_spec x.l3 y.l3 _ e2.2
  have := lt64 (U256.subStep x.l0 y.l0 0).1
  have := lt64 (U256.subStep x.l1 y.l1 (U256.subStep x.l0 y.l0 0).2).1
  have := lt64 (U256.subStep x.l2 y.l2 (U256.subStep x.l1 y.l1 (U256.subStep x.l0 y.l0 0).2).2).1
  have := lt64 (U256.subStep x.l3 y.l3 (U256.subStep x.l2 y.l2 (U256.subStep x.l1 y.l1
    (U256.subStep x.l0 y.l0 0).2).2).2).1
  split
  · next h =>
    have h' : ¬ y.toNat ≤ x.toNat := by
      simp only [U256.toNat]; simp at h; omega
    rw [ite_eq_right h']; rfl
  · next h =>
    have h' : y.toNat ≤ x.toNat := by
      simp only [U256.toNat]; simp at h; omega
    rw [ite_eq_left h', map_ok]; congr 1
    simp at h; simp only [U256.toNat] at h' ⊢; omega

private theorem mulStep_spec (a r : UInt64) (c : Nat) :
    (U256.mulStep a r c).1.toNat + 2 ^ 64 * (U256.mulStep a r c).2 = a.toNat * r.toNat + c := by
  simp only [U256.mulStep, toNat_ofNat_eq, Nat.shiftRight_eq_div_pow]; omega

private theorem mul_lt_128 (a r : UInt64) : a.toNat * r.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by have := lt64 a; omega) (by have := lt64 r; omega)

/-- Every `u128` intermediate `product` of `checked_mul_u64` stays below `2^128`: the Rust
`u128` arithmetic never wraps, and the carry stays below `2^64`. -/
theorem mulStep_no_u128_overflow (a r : UInt64) (c : Nat) (hc : c < 2 ^ 64) :
    a.toNat * r.toNat + c < 2 ^ 128 ∧ (U256.mulStep a r c).2 < 2 ^ 64 := by
  have := mul_lt_128 a r
  simp only [U256.mulStep, Nat.shiftRight_eq_div_pow]; omega

/-- Every `u128` intermediate `sum` of `checked_add` stays below `2^128` (in fact `2^65`). -/
theorem addStep_no_u128_overflow (a b : UInt64) (c : Nat) (hc : c ≤ 1) :
    a.toNat + b.toNat + c < 2 ^ 128 := by
  have := lt64 a; have := lt64 b; omega

private theorem toNat_mul (x : U256) (r : Nat) :
    x.toNat * r = x.l0.toNat * r + 2 ^ 64 * (x.l1.toNat * r) + 2 ^ 128 * (x.l2.toNat * r) +
      2 ^ 192 * (x.l3.toNat * r) := by
  simp only [U256.toNat, Nat.add_mul, Nat.mul_assoc]

/-- A wide amount times a `u64` factor is computed exactly, and refused (`U256Overflow`)
exactly when the product reaches `2^256`. -/
theorem checkedMulU64_refines (x : U256) (r : UInt64) :
    (U256.checkedMulU64 x r).map U256.toNat = Spec.checkedMulU64 x.toNat r.toNat := by
  simp only [U256.checkedMulU64, Spec.checkedMulU64, bne0]
  have e0 := mulStep_spec x.l0 r 0
  have c0 := (mulStep_no_u128_overflow x.l0 r 0 (by omega)).2
  have e1 := mulStep_spec x.l1 r (U256.mulStep x.l0 r 0).2
  have c1 := (mulStep_no_u128_overflow x.l1 r _ c0).2
  have e2 := mulStep_spec x.l2 r (U256.mulStep x.l1 r (U256.mulStep x.l0 r 0).2).2
  have c2 := (mulStep_no_u128_overflow x.l2 r _ c1).2
  have e3 := mulStep_spec x.l3 r
    (U256.mulStep x.l2 r (U256.mulStep x.l1 r (U256.mulStep x.l0 r 0).2).2).2
  have := lt64 (U256.mulStep x.l0 r 0).1
  have := lt64 (U256.mulStep x.l1 r (U256.mulStep x.l0 r 0).2).1
  have := lt64 (U256.mulStep x.l2 r (U256.mulStep x.l1 r (U256.mulStep x.l0 r 0).2).2).1
  have := lt64 (U256.mulStep x.l3 r (U256.mulStep x.l2 r (U256.mulStep x.l1 r
    (U256.mulStep x.l0 r 0).2).2).2).1
  have hm := toNat_mul x r.toNat
  split
  · next h =>
    have h' : ¬ x.toNat * r.toNat < 2 ^ 256 := by simp at h; omega
    rw [ite_eq_right h']; rfl
  · next h =>
    have h' : x.toNat * r.toNat < 2 ^ 256 := by simp at h; omega
    rw [ite_eq_left h', map_ok]; congr 1
    simp at h; rw [hm]; simp only [U256.toNat]; omega

/-- Shifting a wide amount up by one limb multiplies it by `2^64`, and is refused
(`U256Overflow`) exactly when the amount is `2^192` or more. -/
theorem checkedShl64_refines (x : U256) :
    (U256.checkedShl64 x).map U256.toNat = Spec.checkedShl64 x.toNat := by
  have := lt64 x.l0; have := lt64 x.l1; have := lt64 x.l2; have := lt64 x.l3
  simp only [U256.checkedShl64, Spec.checkedShl64, bne0]
  split
  · next h =>
    have h' : ¬ x.toNat < 2 ^ 192 := by simp at h; simp only [U256.toNat]; omega
    rw [ite_eq_right h']; rfl
  · next h =>
    have h' : x.toNat < 2 ^ 192 := by simp at h; simp only [U256.toNat]; omega
    rw [ite_eq_left h', map_ok]; congr 1
    simp at h; simp only [U256.toNat]; simp; omega

/-- A wide amount times a `u128` factor is computed exactly by the three checked steps (`rhs`
is a Rust `u128`). -/
theorem checkedMulU128_refines (x : U256) (r : Nat) (hr : r < 2 ^ 128) :
    (U256.checkedMulU128 x r).map U256.toNat = Spec.checkedMulU128 x.toNat r := by
  unfold U256.checkedMulU128 Spec.checkedMulU128
  apply map_bind U256.toNat U256.toNat
  · rw [checkedMulU64_refines, toNat_ofNat_eq]
  · intro low
    apply map_bind U256.toNat U256.toNat
    · rw [checkedMulU64_refines, toNat_ofNat_eq, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
    · intro high
      apply map_bind U256.toNat U256.toNat
      · exact checkedShl64_refines high
      · intro high'
        exact checkedAdd_refines low high'

/-- The three checked steps of `checked_mul_u128` compute exactly `a·r`, and refuse
(`U256Overflow`) exactly when `a·r` reaches `2^256`: no intermediate step can fail while the
full product fits, for every `a` and every `r`. -/
theorem checkedMulU128_eq (a r : Nat) :
    Spec.checkedMulU128 a r =
      if a * r < 2 ^ 256 then .ok (a * r) else .error .u256Overflow := by
  have hr : a * r = a * (r % 2 ^ 64) + a * (r / 2 ^ 64) * 2 ^ 64 := by
    rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mul_comm (r / 2 ^ 64), Nat.mod_add_div]
  simp only [Spec.checkedMulU128, Spec.checkedMulU64, Spec.checkedShl64, Spec.checkedAdd]
  by_cases h1 : a * (r % 2 ^ 64) < 2 ^ 256
  · by_cases h2 : a * (r / 2 ^ 64) < 2 ^ 256
    · by_cases h3 : a * (r / 2 ^ 64) < 2 ^ 192
      · by_cases h4 : a * (r % 2 ^ 64) + a * (r / 2 ^ 64) * 2 ^ 64 < 2 ^ 256
        · have h5 : a * r < 2 ^ 256 := by omega
          simp only [h1, h2, h3, h4, h5, ite_true, bind, Except.bind]
          rw [hr]
        · have h5 : ¬ a * r < 2 ^ 256 := by omega
          simp only [h1, h2, h3, h4, h5, ite_true, ite_false, bind, Except.bind]
      · have h5 : ¬ a * r < 2 ^ 256 := by
          have : a * (r / 2 ^ 64) * 2 ^ 64 ≥ 2 ^ 192 * 2 ^ 64 :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        simp only [h1, h2, h3, h5, ite_true, ite_false, bind, Except.bind]
    · have h5 : ¬ a * r < 2 ^ 256 := by
        have : a * (r / 2 ^ 64) * 2 ^ 64 ≥ a * (r / 2 ^ 64) :=
          Nat.le_mul_of_pos_right _ (by decide)
        omega
      simp only [h1, h2, h5, ite_true, ite_false, bind, Except.bind]
  · have h5 : ¬ a * r < 2 ^ 256 := by omega
    simp only [h1, h5, ite_false, bind, Except.bind]

/-! ### Bits -/

private theorem toNat_nest (x : U256) :
    x.toNat = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * x.l3.toNat + x.l2.toNat) + x.l1.toNat) + x.l0.toNat := by
  simp only [U256.toNat]; omega

/-- Bit `j` of a wide amount is bit `j % 64` of limb `j / 64`. -/
theorem testBit_toNat (x : U256) (j : Nat) (hj : j < 256) :
    x.toNat.testBit j = (x.get (j / 64)).toNat.testBit (j % 64) := by
  rw [toNat_nest, Nat.testBit_two_pow_mul_add _ (lt64 x.l0),
    Nat.testBit_two_pow_mul_add _ (lt64 x.l1), Nat.testBit_two_pow_mul_add _ (lt64 x.l2)]
  by_cases h0 : j < 64
  · rw [show j / 64 = 0 by omega, show j % 64 = j by omega]; simp [h0, U256.get]
  by_cases h1 : j - 64 < 64
  · rw [show j / 64 = 1 by omega, show j % 64 = j - 64 by omega]; simp [h0, h1, U256.get]
  by_cases h2 : j - 64 - 64 < 64
  · rw [show j / 64 = 2 by omega, show j % 64 = j - 64 - 64 by omega]
    simp [h0, h1, h2, U256.get]
  · rw [show j / 64 = 3 by omega, show j % 64 = j - 64 - 64 - 64 by omega]
    simp [h0, h1, h2, U256.get]

/-- Reading bit `i` from the limbs gives bit `i` of the amount (`i < 256`, the only indexes the
division calls it with). -/
theorem bit_refines (x : U256) (i : Nat) (hi : i < 256) :
    U256.bit x i = Spec.bit x.toNat i := by
  rw [Spec.bit, testBit_toNat x i hi, U256.bit, Nat.testBit_eq_decide_div_mod_eq]
  have hs : (UInt64.ofNat (i % 64)).toNat = i % 64 := by rw [toNat_ofNat_eq]; omega
  generalize x.get (i / 64) = g
  have : ((g >>> UInt64.ofNat (i % 64)) &&& 1).toNat = g.toNat / 2 ^ (i % 64) % 2 := by
    simp [UInt64.toNat_and, UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow,
      Nat.and_one_is_mod]
  rw [bne0, this]
  cases Nat.mod_two_eq_zero_or_one (g.toNat / 2 ^ (i % 64)) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem shlStep_spec (r c : UInt64) (hc : c.toNat ≤ 1) :
    (U256.shlStep r c).1.toNat = 2 * (r.toNat % 2 ^ 63) + c.toNat ∧
    (U256.shlStep r c).2.toNat = r.toNat / 2 ^ 63 := by
  have := lt64 r
  simp only [U256.shlStep, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  constructor
  · have h1 : r.toNat * 2 ^ ((1 : UInt64).toNat % 64) % 2 ^ 64 = 2 ^ 1 * (r.toNat % 2 ^ 63) := by
      simp <;> omega
    rw [h1, ← Nat.two_pow_add_eq_or_of_lt (by omega : c.toNat < 2 ^ 1)]
  · simp

/-- The remainder shift of the division doubles the remainder whenever its top bit is clear
(inside the loop the remainder is always below `2^255`, see `divLoop_correct`). -/
theorem shl1_toNat (x : U256) (h : x.toNat < 2 ^ 255) : (U256.shl1 x).toNat = 2 * x.toNat := by
  have := lt64 x.l0; have := lt64 x.l1; have := lt64 x.l2; have := lt64 x.l3
  have z : (0 : UInt64).toNat = 0 := rfl
  have e0 := shlStep_spec x.l0 0 (by omega)
  have e1 := shlStep_spec x.l1 (U256.shlStep x.l0 0).2 (by omega)
  have e2 := shlStep_spec x.l2 (U256.shlStep x.l1 (U256.shlStep x.l0 0).2).2 (by omega)
  have e3 := shlStep_spec x.l3
    (U256.shlStep x.l2 (U256.shlStep x.l1 (U256.shlStep x.l0 0).2).2).2 (by omega)
  simp only [U256.toNat] at h
  simp only [U256.shl1, U256.toNat]
  omega

/-- The division's overflow exit fires only when the remainder's top bit is set. -/
private theorem top_bit_clear (r : U256) (h : r.toNat < 2 ^ 255) : (r.l3 >>> 63 != 0) = false := by
  have := lt64 r.l0; have := lt64 r.l1; have := lt64 r.l2
  have : r.l3.toNat < 2 ^ 63 := by simp only [U256.toNat] at h; omega
  rw [bne0]; simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega

private theorem get_set (q : U256) (i j : Nat) (hi : i < 4) (hj : j < 4) (v : UInt64) :
    (q.set i v).get j = if i = j then v else q.get j := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;> rfl

/-- Setting quotient bit `k` adds `2^k` when the quotient is a multiple of `2^(k+1)` (the loop
only sets bit `k < 256` after bits `k+1…` are final and bits `≤ k` are still zero). -/
theorem orBit_toNat (q : U256) (k : Nat) (hk : k < 256) (hq : q.toNat % 2 ^ (k + 1) = 0) :
    (U256.orBit q k).toNat = q.toNat + 2 ^ k := by
  have hor : (U256.orBit q k).toNat = q.toNat ||| 2 ^ k := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hj : j < 256
    · rw [testBit_toNat _ j hj, testBit_toNat _ j hj, U256.orBit,
        get_set _ _ _ (by omega) (by omega)]
      by_cases hb : k / 64 = j / 64
      · rw [ite_eq_left hb, UInt64.toNat_or, Nat.testBit_or, hb]
        have h1 : ((1 : UInt64) <<< UInt64.ofNat (k % 64)).toNat = 2 ^ (k % 64) := by
          have hs : (UInt64.ofNat (k % 64)).toNat = k % 64 := by rw [toNat_ofNat_eq]; omega
          simp only [UInt64.toNat_shiftLeft, hs, Nat.shiftLeft_eq]
          rw [Nat.mod_eq_of_lt (by omega : k % 64 < 64)]
          simp only [UInt64.toNat_one, Nat.one_mul]
          exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
        rw [h1, Nat.testBit_two_pow]
        have : (k % 64 = j % 64) ↔ (k = j) := by omega
        simp [this]
      · rw [ite_eq_right hb]
        have : k ≠ j := by omega
        simp [this]
    · have h1 := U256.toNat_lt (U256.orBit q k)
      have h2 := U256.toNat_lt q
      have hp : 2 ^ 256 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
      have : k ≠ j := by omega
      simp [this]
  rw [hor]
  have hq' : q.toNat = 2 ^ (k + 1) * (q.toNat / 2 ^ (k + 1)) := by
    have := Nat.div_add_mod q.toNat (2 ^ (k + 1)); omega
  rw [hq']
  exact (Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)) _).symm

/-! ### Division -/

private theorem ok_of_map {α β ε : Type} {f : α → β} {m : Except ε α} {v : β}
    (h : m.map f = .ok v) : ∃ a, m = .ok a ∧ f a = v := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

/-- One step of long division: from the quotient and remainder of `X / 2` by `D`, the doubled
remainder plus the next bit decides the next quotient bit and the next remainder. -/
private theorem div_step_arith (X D : Nat) (hD : 0 < D) :
    let T := 2 * (X / 2 % D) + X % 2
    (D ≤ T → X / D = 2 * (X / 2 / D) + 1 ∧ X % D = T - D) ∧
    (T < D → X / D = 2 * (X / 2 / D) ∧ X % D = T) := by
  intro T
  have hX : 2 * (X / 2) + X % 2 = X := Nat.div_add_mod X 2
  have hM : D * (X / 2 / D) + X / 2 % D = X / 2 := Nat.div_add_mod (X / 2) D
  have hm : X / 2 % D < D := Nat.mod_lt _ hD
  have hb : X % 2 < 2 := Nat.mod_lt _ (by decide)
  have e1 : D * (2 * (X / 2 / D) + 1) = 2 * (D * (X / 2 / D)) + D := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  have e2 : D * (2 * (X / 2 / D)) = 2 * (D * (X / 2 / D)) := by
    rw [Nat.mul_left_comm]
  constructor
  · intro h
    exact (Nat.div_mod_unique hD).mpr ⟨by omega, by omega⟩
  · intro h
    exact (Nat.div_mod_unique hD).mpr ⟨by omega, by omega⟩

private theorem mul_shift_one (A W : Nat) : A * (W * 2) + W = (2 * A + 1) * W := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm W 2, ← Nat.mul_assoc, Nat.mul_comm A 2]

private theorem mul_shift_zero (A W : Nat) : A * (W * 2) = 2 * A * W := by
  rw [Nat.mul_comm W 2, ← Nat.mul_assoc, Nat.mul_comm A 2]

private theorem pair_map_ok (q r : U256) :
    Except.map (ε := MathError) (fun p : U256 × U256 => (p.1.toNat, p.2.toNat)) (.ok (q, r)) =
      .ok (q.toNat, r.toNat) := rfl

/-- Loop invariant of `div_rem_bounded`: with `k` bits left to process, the limb quotient is
`(N / 2^k) / D · 2^k` and the limb remainder is `(N / 2^k) mod D`. From there the loop ends with
exactly `N / D` and `N mod D`, and never takes its `U256Overflow` exit (the remainder is always
below `N / 2 < 2^255`, so its top bit is clear). -/
theorem divLoop_correct (n d : U256) (hd : 0 < d.toNat) :
    ∀ k q r, k ≤ 256 → q.toNat = n.toNat / 2 ^ k / d.toNat * 2 ^ k →
      r.toNat = n.toNat / 2 ^ k % d.toNat →
      (U256.divLoop n d k q r).map (fun p => (p.1.toNat, p.2.toNat)) =
        .ok (n.toNat / d.toNat, n.toNat % d.toNat)
  | 0, q, r, _, hq, hr => by
    simp only [U256.divLoop, pair_map_ok, hq, hr, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  | k + 1, q, r, hk, hq, hr => by
    have hN := U256.toNat_lt n
    have hpk : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    -- X = N / 2^k, M = X / 2 = N / 2^(k+1)
    have hXM : n.toNat / 2 ^ k / 2 = n.toNat / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, hpk]
    have hR : r.toNat < 2 ^ 255 := by
      rw [hr]
      have h1 : n.toNat / 2 ^ (k + 1) % d.toNat ≤ n.toNat / 2 ^ (k + 1) := Nat.mod_le _ _
      have h2 : n.toNat / 2 ^ (k + 1) ≤ n.toNat / 2 :=
        Nat.div_le_div_left (by rw [hpk]; omega) (by decide)
      omega
    have hb : U256.bit n k = decide (n.toNat / 2 ^ k % 2 = 1) := by
      rw [bit_refines n k (by omega), Spec.bit, Nat.testBit_eq_decide_div_mod_eq]
    have hr2 : ∃ r2, (if U256.bit n k = true then U256.checkedAdd (U256.shl1 r) U256.ONE
        else Except.ok (U256.shl1 r)) = .ok r2 ∧
        r2.toNat = 2 * r.toNat + n.toNat / 2 ^ k % 2 := by
      by_cases hbit : n.toNat / 2 ^ k % 2 = 1
      · rw [hb]; simp only [hbit, decide_true, ite_true]
        have := checkedAdd_refines (U256.shl1 r) U256.ONE
        rw [shl1_toNat r hR, show U256.ONE.toNat = 1 from rfl, Spec.checkedAdd,
          ite_eq_left (by omega)] at this
        obtain ⟨a, ha, hav⟩ := ok_of_map this
        exact ⟨a, ha, by omega⟩
      · rw [hb]; simp only [hbit, decide_false, Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, by rw [shl1_toNat r hR]; omega⟩
    obtain ⟨r2, h2eq, h2val⟩ := hr2
    have arith := div_step_arith (n.toNat / 2 ^ k) d.toNat hd
    simp only [hXM] at arith
    rw [← hr] at arith
    simp only [U256.divLoop, top_bit_clear r hR, Bool.false_eq_true, ite_false, h2eq]
    rw [compare_refines, Spec.compare]
    have hqmod : q.toNat % 2 ^ (k + 1) = 0 := by rw [hq]; exact Nat.mul_mod_left _ _
    by_cases hT : d.toNat ≤ 2 * r.toNat + n.toNat / 2 ^ k % 2
    · obtain ⟨hdiv, hmod⟩ := arith.1 hT
      have hlt : ¬ r2.toNat < d.toNat := by omega
      rw [ite_eq_right hlt]
      have hsub := checkedSub_refines r2 d
      rw [Spec.checkedSub, ite_eq_left (by omega)] at hsub
      obtain ⟨r3, h3eq, h3val⟩ := ok_of_map hsub
      have hc : ((if r2.toNat = d.toNat then Ordering.eq else Ordering.gt) != Ordering.lt)
          = true := by split <;> rfl
      rw [ite_eq_left hc, h3eq]
      dsimp only
      apply divLoop_correct n d hd k (U256.orBit q k) r3 (by omega)
      · rw [orBit_toNat q k (by omega) hqmod, hq, hdiv, hpk, mul_shift_one]
      · rw [h3val, h2val, hmod]
    · obtain ⟨hdiv, hmod⟩ := arith.2 (by omega)
      have hlt : r2.toNat < d.toNat := by omega
      simp only [hlt, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
      apply divLoop_correct n d hd k q r2 (by omega)
      · rw [hq, hdiv, hpk, mul_shift_zero]
      · rw [h2val, hmod]

private theorem width_of_ne (v : UInt64) (h : v.toNat ≠ 0) :
    64 - U256.leadingZeros v = v.toNat.log2 + 1 ∧ v.toNat.log2 < 64 ∧
      v.toNat < 2 ^ (v.toNat.log2 + 1) := by
  have hv : v ≠ 0 := fun e => h ((u64_eq_zero_iff v).1 e)
  have hl : v.toNat.log2 < 64 := (Nat.log2_lt h).2 (lt64 v)
  refine ⟨?_, hl, Nat.lt_log2_self⟩
  simp only [U256.leadingZeros, hv, ite_false]; omega

private theorem lt_shift (lo v L : Nat) (c : Nat) (hlo : lo < 2 ^ c) (hv : v < 2 ^ (L + 1)) :
    lo + 2 ^ c * v < 2 ^ (c + (L + 1)) := by
  rw [Nat.pow_add]
  have : 2 ^ c * (v + 1) ≤ 2 ^ c * 2 ^ (L + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at this; omega

/-- `significant_bits` bounds the numerator: `N < 2^significant_bits ≤ 2^256`. -/
theorem significantBits_spec (x : U256) :
    x.toNat < 2 ^ x.significantBits ∧ x.significantBits ≤ 256 := by
  have := lt64 x.l0; have := lt64 x.l1; have := lt64 x.l2; have := lt64 x.l3
  simp only [U256.significantBits, bne0]
  by_cases h3 : x.l3.toNat = 0
  · by_cases h2 : x.l2.toNat = 0
    · by_cases h1 : x.l1.toNat = 0
      · by_cases h0 : x.l0.toNat = 0
        · simp only [h3, h2, h1, h0, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
          simp only [U256.toNat, h3, h2, h1, h0]; decide
        · obtain ⟨e, hl, hv⟩ := width_of_ne x.l0 h0
          simp only [h3, h2, h1, h0, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ite_false, ite_true, e]
          simp only [U256.toNat, h3, h2, h1, Nat.zero_mul, Nat.zero_add]; constructor <;> omega
      · obtain ⟨e, hl, hv⟩ := width_of_ne x.l1 h1
        simp only [h3, h2, h1, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_false, ite_true, e]
        have := lt_shift x.l0.toNat x.l1.toNat x.l1.toNat.log2 64 (lt64 _) hv
        simp only [U256.toNat, h3, h2]; constructor <;> omega
    · obtain ⟨e, hl, hv⟩ := width_of_ne x.l2 h2
      simp only [h3, h2, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_false, ite_true, e]
      have := lt_shift (x.l0.toNat + 2 ^ 64 * x.l1.toNat) x.l2.toNat x.l2.toNat.log2 128
        (by omega) hv
      simp only [U256.toNat, h3]; constructor <;> omega
  · obtain ⟨e, hl, hv⟩ := width_of_ne x.l3 h3
    simp only [h3, decide_false, Bool.not_false, ite_true, e]
    have := lt_shift (x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat) x.l3.toNat
      x.l3.toNat.log2 192 (by omega) hv
    simp only [U256.toNat]; constructor <;> omega

private theorem zero_iff (d : U256) : d = U256.ZERO ↔ d.toNat = 0 := by
  have := lt64 d.l0; have := lt64 d.l1; have := lt64 d.l2; have := lt64 d.l3
  constructor
  · intro h; subst h; rfl
  · intro h
    have h0 : d.l0 = 0 := (u64_eq_zero_iff _).2 (by simp only [U256.toNat] at h; omega)
    have h1 : d.l1 = 0 := (u64_eq_zero_iff _).2 (by simp only [U256.toNat] at h; omega)
    have h2 : d.l2 = 0 := (u64_eq_zero_iff _).2 (by simp only [U256.toNat] at h; omega)
    have h3 : d.l3 = 0 := (u64_eq_zero_iff _).2 (by simp only [U256.toNat] at h; omega)
    cases d; simp_all [U256.ZERO]

private theorem join128 (a b : UInt64) :
    a.toNat ||| (b.toNat <<< 64) = a.toNat + 2 ^ 64 * b.toNat := by
  rw [Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (lt64 a)]
  omega

/-- `div_rem_bounded` returns exactly the floor quotient and the remainder of every 256-bit
numerator by every non-zero 256-bit divisor, through the `u128` fast path or the bit loop, and
refuses only a zero divisor (`ZeroDenominator`). Its `U256Overflow` exit is dead code. -/
theorem divRemBounded_refines (n d : U256) :
    (U256.divRemBounded n d).map (fun p => (p.1.toNat, p.2.toNat)) =
      Spec.divRemBounded n.toNat d.toNat := by
  unfold U256.divRemBounded Spec.divRemBounded
  by_cases hz : d = U256.ZERO
  · rw [ite_eq_left hz, ite_eq_left ((zero_iff d).1 hz)]; rfl
  have hd : d.toNat ≠ 0 := fun h => hz ((zero_iff d).2 h)
  rw [ite_eq_right hz, ite_eq_right hd]
  by_cases hf : n.l2 = 0 ∧ n.l3 = 0 ∧ d.l2 = 0 ∧ d.l3 = 0
  · rw [ite_eq_left hf]
    obtain ⟨a, b, c, e⟩ := hf
    have hn : n.toNat = n.l0.toNat + 2 ^ 64 * n.l1.toNat := by simp [U256.toNat, a, b]
    have hd' : d.toNat = d.l0.toNat + 2 ^ 64 * d.l1.toNat := by simp [U256.toNat, c, e]
    have hn128 : n.toNat < 2 ^ 128 := by have := lt64 n.l0; have := lt64 n.l1; omega
    rw [join128, join128, ← hn, ← hd']
    simp only [map_ok]
    rw [fromU128_refines _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn128),
      fromU128_refines _ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn128)]
    rfl
  · rw [ite_eq_right hf]
    obtain ⟨hlt, hle⟩ := significantBits_spec n
    apply divLoop_correct n d (Nat.pos_of_ne_zero hd) _ _ _ hle
    · rw [Nat.div_eq_of_lt hlt, Nat.zero_div, Nat.zero_mul]; rfl
    · rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; rfl

/-- `div_ceil_bounded` returns exactly the ceiling of `N / D` for every non-zero divisor, and
refuses only a zero divisor: its checked `+1` can never overflow. -/
theorem divCeilBounded_refines (n d : U256) :
    (U256.divCeilBounded n d).map U256.toNat = Spec.divCeilBounded n.toNat d.toNat := by
  unfold U256.divCeilBounded Spec.divCeilBounded
  have h := divRemBounded_refines n d
  cases hm : U256.divRemBounded n d with
  | error e =>
    rw [hm] at h
    rw [← h]; rfl
  | ok p =>
    rw [hm] at h
    rw [← h]
    obtain ⟨q, r⟩ := p
    show (if r = U256.ZERO then Except.ok q else U256.checkedAdd q U256.ONE).map U256.toNat =
      (if r.toNat = 0 then Except.ok q.toNat else Spec.checkedAdd q.toNat 1)
    by_cases hr : r = U256.ZERO
    · rw [ite_eq_left hr, ite_eq_left ((zero_iff r).1 hr)]; rfl
    · rw [ite_eq_right hr, ite_eq_right (fun h' => hr ((zero_iff r).2 h')), checkedAdd_refines]
      rfl

/-- `ceilDiv` is the floor quotient plus one exactly when the division is not exact. -/
theorem ceilDiv_eq (N D : Nat) (hD : 0 < D) :
    ceilDiv N D = N / D + (if N % D = 0 then 0 else 1) := by
  have hdm := Nat.div_add_mod N D
  have hml := Nat.mod_lt N hD
  unfold ceilDiv
  by_cases hr : N % D = 0
  · rw [ite_eq_left hr, Nat.add_zero]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  · rw [ite_eq_right hr]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

/-- Closed form of `div_ceil_bounded` on the specification: for every 256-bit numerator and
non-zero divisor it is exactly `⌈N / D⌉`; a zero divisor is refused with `ZeroDenominator`. -/
theorem divCeilBounded_eq (N D : Nat) (hN : N < 2 ^ 256) :
    Spec.divCeilBounded N D =
      if D = 0 then .error .zeroDenominator else .ok (ceilDiv N D) := by
  unfold Spec.divCeilBounded Spec.divRemBounded
  by_cases hD : D = 0
  · simp [hD, bind, Except.bind]
  · simp only [hD, ite_false, bind, Except.bind]
    have hdm := Nat.div_add_mod N D
    have hml := Nat.mod_lt N (Nat.pos_of_ne_zero hD)
    have hc := ceilDiv_eq N D (Nat.pos_of_ne_zero hD)
    by_cases hr : N % D = 0
    · simp only [hr, ite_true, hc, Nat.add_zero]
    · simp only [hr, ite_false, hc, Spec.checkedAdd]
      have hD2 : 2 ≤ D := by
        by_cases h1 : D = 1
        · subst h1; exact absurd (Nat.mod_one N) hr
        · omega
      have : N / D ≤ N / 2 := Nat.div_le_div_left hD2 (by decide)
      have : N / D + 1 < 2 ^ 256 := by omega
      simp only [this, ite_true]

end ColadaEngine.Proofs
