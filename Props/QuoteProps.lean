/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import Spec.Quote
import Mathlib.Tactic.SplitIfs
import Mathlib.Order.MinMax

/-!
# Properties of the hand specification of the PropAMM pricing

Properties of the hand specification of the PropAMM pricing (`RealSpec.Quote`) that the product
relies on. Pure integer arithmetic; they carry over to the extracted Rust through the equality
theorems kept outside this repository.
-/

namespace RealSpec.Quote

/-! ## Inventory widening -/

theorem inventoryWidening_ok (s : Int) (p d c : Nat) (hd : d ≠ 0) :
    inventoryWidening s p d c = .ok (min (s.natAbs * c * 10000 / (d * max p 1)) c) := by
  unfold inventoryWidening
  by_cases hc : c = 0
  · subst hc; simp [hd]
  · simp [hd, hc]

/-- The widening never exceeds its cap. -/
theorem inventoryWidening_le_cap {s : Int} {p d c w : Nat}
    (h : inventoryWidening s p d c = .ok w) : w ≤ c := by
  unfold inventoryWidening at h
  split_ifs at h with h1 h2
  · cases h; exact Nat.zero_le _
  · cases h; exact Nat.min_le_right _ _

/-- The widening is refused exactly when the depth is zero. -/
theorem inventoryWidening_error {s : Int} {p d c e : Nat}
    (h : inventoryWidening s p d c = .error e) : d = 0 ∧ e = INVALID_STATE := by
  unfold inventoryWidening at h
  split_ifs at h with h1 h2
  · cases h; exact ⟨h1, rfl⟩

/-- The widening grows with the size of the skew. -/
theorem inventoryWidening_mono {s₁ s₂ : Int} {p d c w₁ w₂ : Nat} (hs : s₁.natAbs ≤ s₂.natAbs)
    (h₁ : inventoryWidening s₁ p d c = .ok w₁) (h₂ : inventoryWidening s₂ p d c = .ok w₂) :
    w₁ ≤ w₂ := by
  unfold inventoryWidening at h₁ h₂
  split_ifs at h₁ h₂ with h1 h2
  · cases h₁; cases h₂; exact Nat.le_refl _
  · cases h₁; cases h₂
    apply min_le_min_right
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)

/-- At zero skew there is no widening. -/
theorem inventoryWidening_zero (p d c : Nat) (hd : d ≠ 0) : inventoryWidening 0 p d c = .ok 0 := by
  rw [inventoryWidening_ok 0 p d c hd]; simp

/-! ## Total spread -/

/-- The total spread is the base plus `min(widening + volatility, headroom)`. -/
theorem effectiveTotalSpread_eq {base mt p d vm ve : Nat} {s : Int} {t : Nat}
    (h : effectiveTotalSpread base mt p d vm ve s = .ok t) :
    ∃ w, inventoryWidening s p d (max base mt - base) = .ok w ∧ w ≤ max base mt - base ∧
      t = base + min (w + ve * vm / 2 ^ 32) (max base mt - base) := by
  unfold effectiveTotalSpread at h
  split at h
  · cases h
  rename_i w hw
  cases h
  refine ⟨w, hw, inventoryWidening_le_cap hw, ?_⟩
  have hb : base ≤ max base mt := Nat.le_max_left _ _
  generalize ve * vm / 2 ^ 32 = V
  generalize max base mt = M at *
  have hwle := inventoryWidening_le_cap hw
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- The total spread is never below the base spread and never above `max(base, maxTotal)`. -/
theorem effectiveTotalSpread_bounds {base mt p d vm ve : Nat} {s : Int} {t : Nat}
    (h : effectiveTotalSpread base mt p d vm ve s = .ok t) : base ≤ t ∧ t ≤ max base mt := by
  obtain ⟨w, -, hw, rfl⟩ := effectiveTotalSpread_eq h
  have hb : base ≤ max base mt := Nat.le_max_left _ _
  constructor
  · exact Nat.le_add_right _ _
  · have := Nat.min_le_right (w + ve * vm / 2 ^ 32) (max base mt - base)
    omega

/-- The total spread is refused exactly when the depth is zero. -/
theorem effectiveTotalSpread_error {base mt p d vm ve : Nat} {s : Int} {e : Nat}
    (h : effectiveTotalSpread base mt p d vm ve s = .error e) : d = 0 ∧ e = INVALID_STATE := by
  unfold effectiveTotalSpread at h
  split at h
  · rename_i e' he; cases h; exact inventoryWidening_error he
  · cases h

theorem effectiveTotalSpread_ok_of_depth {base mt p d vm ve : Nat} (s : Int) (hd : d ≠ 0) :
    ∃ t, effectiveTotalSpread base mt p d vm ve s = .ok t := by
  cases h : effectiveTotalSpread base mt p d vm ve s with
  | ok t => exact ⟨t, rfl⟩
  | error e => exact absurd (effectiveTotalSpread_error h).1 hd

/-- The total spread grows with the size of the skew. -/
theorem effectiveTotalSpread_mono {base mt p d vm ve : Nat} {s₁ s₂ : Int} {t₁ t₂ : Nat}
    (hs : s₁.natAbs ≤ s₂.natAbs)
    (h₁ : effectiveTotalSpread base mt p d vm ve s₁ = .ok t₁)
    (h₂ : effectiveTotalSpread base mt p d vm ve s₂ = .ok t₂) : t₁ ≤ t₂ := by
  obtain ⟨w₁, hw₁, -, rfl⟩ := effectiveTotalSpread_eq h₁
  obtain ⟨w₂, hw₂, -, rfl⟩ := effectiveTotalSpread_eq h₂
  have := inventoryWidening_mono hs hw₁ hw₂
  generalize ve * vm / 2 ^ 32 = V
  generalize max base mt - base = H
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- With base spread 0, no volatility and zero skew the total spread is 0. -/
theorem effectiveTotalSpread_base0_flat (mt p d vm : Nat) (hd : d ≠ 0) :
    effectiveTotalSpread 0 mt p d vm 0 0 = .ok 0 := by
  unfold effectiveTotalSpread
  rw [inventoryWidening_zero p d _ hd]
  simp

/-! ## Applying the spread -/

/-- Below 100 % (`bps ≤ 10⁴`) the spread amount is exactly `⌊price · bps / 10⁴⌋`. -/
theorem spreadAmount_exact {price bps : Nat} (hp : price ≤ U64_MAX) (hb : bps ≤ 10000) :
    spreadAmount price bps = price * bps / 10000 := by
  unfold spreadAmount
  apply Nat.mod_eq_of_lt
  have : price * bps / 10000 ≤ price := by
    apply Nat.div_le_of_le_mul
    calc price * bps ≤ price * 10000 := Nat.mul_le_mul_left _ hb
      _ = 10000 * price := Nat.mul_comm _ _
  unfold U64_MAX at hp
  omega

/-- A buyer never pays less than the price the spread is applied to. -/
theorem applySpread_buyer {price bps : Nat} {size : Int} {sat : Bool} {r : Nat}
    (hp : price ≤ U64_MAX) (hs : 0 < size) (h : applySpread price bps size sat = .ok r) :
    price ≤ r := by
  unfold applySpread at h
  cases sat <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] at h
  · split_ifs at h; cases h; omega
  · cases h; exact le_min (Nat.le_add_right _ _) hp

/-- A seller never receives more than the price the spread is applied to (when it is at least 1;
    the saturating floor is 1). -/
theorem applySpread_seller {price bps : Nat} {size : Int} {sat : Bool} {r : Nat}
    (hp : 1 ≤ price) (hs : size ≤ 0) (h : applySpread price bps size sat = .ok r) :
    r ≤ price := by
  unfold applySpread at h
  have hn : ¬ (0 < size) := by omega
  cases sat <;> simp only [hn, ite_false, Bool.false_eq_true, ite_true] at h
  · split_ifs at h; cases h; omega
  · cases h; exact max_le (Nat.sub_le _ _) hp

/-- The saturating mode always answers. -/
theorem applySpread_sat_ok (price bps : Nat) (size : Int) :
    ∃ r, applySpread price bps size true = .ok r := by
  unfold applySpread
  by_cases hs : 0 < size
  · simp only [hs, ite_true]; exact ⟨_, rfl⟩
  · simp only [hs, ite_true, ite_false]; exact ⟨_, rfl⟩

/-- A buyer's price moves by exactly the spread amount (checked mode) or saturates at
    `u64::MAX`; a seller's by exactly the amount, or saturates at 1. -/
theorem applySpread_buyer_le {price bps : Nat} {size : Int} {sat : Bool} {r : Nat}
    (hs : 0 < size) (h : applySpread price bps size sat = .ok r) :
    r ≤ price + spreadAmount price bps := by
  unfold applySpread at h
  cases sat <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] at h
  · split_ifs at h; cases h; omega
  · cases h; exact Nat.min_le_left _ _

theorem applySpread_seller_ge {price bps : Nat} {size : Int} {sat : Bool} {r : Nat}
    (hs : size ≤ 0) (h : applySpread price bps size sat = .ok r) :
    price - spreadAmount price bps ≤ r := by
  unfold applySpread at h
  have hn : ¬ (0 < size) := by omega
  cases sat <;> simp only [hn, ite_false, Bool.false_eq_true, ite_true] at h
  · split_ifs at h; cases h; omega
  · cases h; exact Nat.le_max_left _ _

/-! ## Premium -/

/-- The premium step moves toward the target and never past it (target above). -/
theorem smoothedPremium_up {prev target : Int} (h : prev ≤ target) :
    ∃ n, smoothedPremium prev target = .ok n ∧ prev ≤ n ∧ n ≤ target := by
  refine ⟨_, rfl, ?_, ?_⟩
  · have : 0 ≤ (target - prev).tdiv 4 := Int.tdiv_nonneg (by omega) (by decide)
    omega
  · have h1 : (target - prev).tdiv 4 = (target - prev) / 4 :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    rw [h1]; omega

/-- The premium step moves toward the target and never past it (target below). -/
theorem smoothedPremium_down {prev target : Int} (h : target ≤ prev) :
    ∃ n, smoothedPremium prev target = .ok n ∧ target ≤ n ∧ n ≤ prev := by
  refine ⟨_, rfl, ?_, ?_⟩
  · have h1 : (target - prev).tdiv 4 = -((prev - target) / 4) := by
      rw [show target - prev = -(prev - target) by omega, Int.neg_tdiv,
        Int.tdiv_eq_ediv_of_nonneg (by omega)]
    rw [h1]; omega
  · have h1 : (target - prev).tdiv 4 = -((prev - target) / 4) := by
      rw [show target - prev = -(prev - target) by omega, Int.neg_tdiv,
        Int.tdiv_eq_ediv_of_nonneg (by omega)]
    rw [h1]; omega

/-- The step is a quarter of the distance, rounded toward zero. -/
theorem smoothedPremium_step (prev target : Int) :
    ∃ n, smoothedPremium prev target = .ok n ∧ (n - prev).natAbs = (target - prev).natAbs / 4 := by
  refine ⟨_, rfl, ?_⟩
  rw [show prev + (target - prev).tdiv 4 - prev = (target - prev).tdiv 4 by omega,
    Int.natAbs_tdiv]
  rfl

end RealSpec.Quote
