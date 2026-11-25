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

end ColadaEngine.Proofs
