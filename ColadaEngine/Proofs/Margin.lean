/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import ColadaEngine.Spec.Margin

/-!
# Properties of the margin specification

Proofs about the margin specification (colada-engine/src/margin.rs).
-/

namespace ColadaEngine

open Margin (U16_MAX)

/-- The margin owed is the exact ceiling of `notional × rate / 10_000` whenever that ceiling fits
    in a `u64`, and `Overflow` exactly when it does not: no other failure, and no rounding in the
    trader's favour, for every `u64` notional and every `u16` rate.
    Hypotheses: the Rust parameter types `u64` and `u16`. -/
theorem marginRequirementCeil_eq (notional rate : Nat) (hn : notional ≤ U64_MAX)
    (hr : rate ≤ U16_MAX) :
    marginRequirementCeil notional rate =
      if (notional * rate + 9999) / 10000 ≤ U64_MAX then .ok ((notional * rate + 9999) / 10000)
      else .error .overflow := by
  have hp : notional * rate ≤ U64_MAX * U16_MAX := Nat.mul_le_mul hn hr
  simp only [U64_MAX, U16_MAX] at hp
  have h1 : ¬ notional * rate > U128_MAX := by simp only [U128_MAX]; omega
  have h2 : ¬ notional * rate + 9999 > U128_MAX := by simp only [U128_MAX]; omega
  unfold marginRequirementCeil
  simp only [h1, h2, ite_false]
  by_cases h3 : (notional * rate + 9999) / 10000 ≤ U64_MAX
  · have h4 : ¬ (notional * rate + 9999) / 10000 > U64_MAX := by omega
    simp only [h3, h4, ite_true, ite_false]
  · have h4 : (notional * rate + 9999) / 10000 > U64_MAX := by omega
    simp only [h3, h4, ite_true, ite_false]

/-- A requirement that is returned covers the margin owed: `r × 10_000 ≥ notional × rate`
    (the trader never posts less than the rate), and it is the least such atom count:
    one atom less would not cover it (the trader never posts a whole atom too much).
    Hypotheses: the Rust parameter types `u64` and `u16`. -/
theorem marginRequirementCeil_ceiling (notional rate r : Nat) (hn : notional ≤ U64_MAX)
    (hr : rate ≤ U16_MAX) (h : marginRequirementCeil notional rate = .ok r) :
    notional * rate ≤ r * 10000 ∧ (r = 0 ∨ (r - 1) * 10000 < notional * rate) := by
  rw [marginRequirementCeil_eq notional rate hn hr] at h
  split at h
  · cases h; omega
  · cases h

/-- `Overflow` happens exactly when the owed margin exceeds `u64::MAX × 10_000`, i.e. when the
    ceiling does not fit in `u64`; below that the requirement always succeeds.
    Hypotheses: the Rust parameter types `u64` and `u16`. -/
theorem marginRequirementCeil_overflow_iff (notional rate : Nat) (hn : notional ≤ U64_MAX)
    (hr : rate ≤ U16_MAX) :
    marginRequirementCeil notional rate = .error .overflow ↔
      U64_MAX * 10000 < notional * rate := by
  rw [marginRequirementCeil_eq notional rate hn hr]
  by_cases h : (notional * rate + 9999) / 10000 ≤ U64_MAX
  · simp only [h, ite_true, reduceCtorEq, false_iff]; simp only [U64_MAX] at *; omega
  · simp only [h, ite_false, true_iff]; simp only [U64_MAX] at *; omega

/-- The requirement is monotone in both the notional and the rate: a smaller position or a lower
    rate never owes more margin, and never fails where the larger one succeeds.
    Hypotheses: the Rust parameter types `u64` and `u16` of the larger arguments. -/
theorem marginRequirementCeil_mono (n₁ n₂ b₁ b₂ r₂ : Nat) (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂)
    (hn₂ : n₂ ≤ U64_MAX) (hb₂ : b₂ ≤ U16_MAX) (h₂ : marginRequirementCeil n₂ b₂ = .ok r₂) :
    ∃ r₁, marginRequirementCeil n₁ b₁ = .ok r₁ ∧ r₁ ≤ r₂ := by
  have hp : n₁ * b₁ ≤ n₂ * b₂ := Nat.mul_le_mul hn hb
  rw [marginRequirementCeil_eq n₂ b₂ hn₂ hb₂] at h₂
  rw [marginRequirementCeil_eq n₁ b₁ (Nat.le_trans hn hn₂) (Nat.le_trans hb hb₂)]
  split at h₂
  · cases h₂
    have hd : (n₁ * b₁ + 9999) / 10000 ≤ (n₂ * b₂ + 9999) / 10000 :=
      Nat.div_le_div_right (by omega)
    refine ⟨(n₁ * b₁ + 9999) / 10000, ?_, hd⟩
    simp only [Nat.le_trans hd (by assumption), ite_true]
  · cases h₂

/-- Unfolds the alias `initialMarginRequirement` (a rewrite fact, closed by `rfl`): the initial
    margin is the margin requirement at the initial rate, as in the Rust, where
    `initial_margin_requirement` only calls `margin_requirement_ceil`. -/
theorem initialMarginRequirement_eq (notional rate : Nat) :
    initialMarginRequirement notional rate = marginRequirementCeil notional rate := rfl

/-- A trader's requested initial margin is accepted exactly when it equals the market's rate or
    lies between the market's rate and 50 %: nobody can open with less margin than the market
    asks. Holds for every pair of naturals (so every pair of `u16`). -/
theorem validateRequestedInitialMargin_ok_iff (requested market : Nat) :
    validateRequestedInitialMargin requested market = .ok () ↔
      requested = market ∨ (market ≤ requested ∧ requested ≤ 5000) := by
  unfold validateRequestedInitialMargin
  by_cases h1 : requested < market <;> by_cases h2 : requested > 5000 <;>
    by_cases h3 : requested = market <;> simp [h1, h2, h3] <;> omega

/-- The only error of `validate_requested_initial_margin` is `InitialMarginOutOfRange`. -/
theorem validateRequestedInitialMargin_error (requested market : Nat) (e : MarginError)
    (h : validateRequestedInitialMargin requested market = .error e) :
    e = .initialMarginOutOfRange := by
  unfold validateRequestedInitialMargin at h
  split at h <;> cases h; rfl

/-- `is_margin_pair_admissible` is exactly the two-row table: the baseline pair 5 % / 2.5 %
    under any oracle settings, or the lower pair 2 % / 1 % with template version ≥ 1, the oracle
    enabled, an age bound in 1..=2 s and a confidence bound in 1..=100 bps. No other margin pair
    (in particular no pair with maintenance ≥ initial or initial > 100 %) is ever admitted.
    Holds for every input (no range hypothesis). -/
theorem isMarginPairAdmissible_iff (i m : Nat) (enabled : Bool) (age : Int) (conf version : Nat) :
    isMarginPairAdmissible i m enabled age conf version = true ↔
      (i = 500 ∧ m = 250) ∨
      (i = 200 ∧ m = 100 ∧ 1 ≤ version ∧ enabled = true ∧ 0 < age ∧ age ≤ 2 ∧
        0 < conf ∧ conf ≤ 100) := by
  unfold isMarginPairAdmissible TIER0_INITIAL_MARGIN_BPS TIER0_MAINTENANCE_MARGIN_BPS
    TIER1_TEMPLATE_VERSION_MIN TIER1_MAX_STALENESS_SECS TIER1_MAX_CONFIDENCE_BPS
    TIER1_INITIAL_MARGIN_BPS TIER1_MAINTENANCE_MARGIN_BPS
  by_cases hg : i > 10000 ∨ m ≥ i
  · have : (decide (i > 10000) || decide (m ≥ i)) = true := by simp; omega
    simp only [this, ite_true]; simp; omega
  · have : (decide (i > 10000) || decide (m ≥ i)) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false]
    by_cases h0 : i = 500 ∧ m = 250
    · obtain ⟨rfl, rfl⟩ := h0; simp
    · have : (i == 500 && m == 250) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      simp only [this, Bool.false_eq_true, ite_false]
      cases enabled <;> simp <;> first | omega | (constructor <;> intro h <;> omega)

/-- `margin_pair_admissible` is exactly the same two-row table without the oracle switch and the
    template version. Holds for every input. -/
theorem marginPairAdmissible_iff (i m : Nat) (age : Int) (conf : Nat) :
    marginPairAdmissible i m age conf = true ↔
      (i = 500 ∧ m = 250) ∨ (i = 200 ∧ m = 100 ∧ 0 < age ∧ age ≤ 2 ∧ 0 < conf ∧ conf ≤ 100) := by
  unfold marginPairAdmissible
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- The full rule is the predicate plus two conditions on the lower pair only: a pair admitted by
    `is_margin_pair_admissible` is always admitted by `margin_pair_admissible`, and the converse
    fails only for the lower pair without an enabled oracle or with template version 0. -/
theorem isMarginPairAdmissible_iff_marginPairAdmissible (i m : Nat) (enabled : Bool) (age : Int)
    (conf version : Nat) :
    isMarginPairAdmissible i m enabled age conf version = true ↔
      marginPairAdmissible i m age conf = true ∧
        ((i = 500 ∧ m = 250) ∨ (enabled = true ∧ 1 ≤ version)) := by
  rw [isMarginPairAdmissible_iff, marginPairAdmissible_iff]
  cases enabled <;> simp <;> first | omega | (constructor <;> intro h <;> omega)

/-- At any rate up to 100 % the requirement never fails: every `u64` notional gets its exact
    ceiling (the `unwrap` of `kani_margin.rs::ceiling_property` succeeds for every `u64`
    notional, not only `u16` ones). Hypotheses: the `u64` notional type, and a rate of at most
    10 000 bps (the rates the admission table allows are 500, 200, 250, 100). -/
theorem marginRequirementCeil_ok_of_rate_le (notional rate : Nat) (hn : notional ≤ U64_MAX)
    (hr : rate ≤ 10000) :
    marginRequirementCeil notional rate = .ok ((notional * rate + 9999) / 10000) := by
  have hp : notional * rate ≤ U64_MAX * 10000 := Nat.mul_le_mul hn hr
  rw [marginRequirementCeil_eq notional rate hn (by simp only [U16_MAX]; omega)]
  have : (notional * rate + 9999) / 10000 ≤ U64_MAX := by simp only [U64_MAX] at *; omega
  simp only [this, ite_true]

end ColadaEngine
