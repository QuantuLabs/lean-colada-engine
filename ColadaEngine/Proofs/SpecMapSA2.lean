/-
  Clauses of the engine's numerical contract (`colada-engine/spec.md`, engine commit 5a45cbd)
  that no earlier theorem stated exactly (continued). Clause ids refer to
  `docs/SPEC_MAP_SA.md`.
-/
import ColadaEngine.Proofs.Funding
import ColadaEngine.Proofs.Discovery

namespace ColadaEngine.SpecMapSA

/-! ## Funding (`funding.rs`) -/

section Funding
open ColadaEngine.Funding

/-- Clause Funding.11 (funding.rs:105): a flat position settles no funding and keeps its carried
    dust untouched, whatever the index move. -/
theorem fundingPnl_zero_size (entry current : Int) (carry : Nat) :
    fundingPnl 0 entry current carry = .ok (0, carry) := rfl

/-- Clause Funding.16 (funding.rs:156 `price_pnl_for_quote_notional`): a zero position, close
    size, entry price or execution price is refused with `InvalidInput` before any arithmetic,
    so no profit or loss is ever computed from a degenerate trade. -/
theorem pricePnl_zero_args (positionSize : Int) (closeAbs entry exec : Nat)
    (h : positionSize = 0 ∨ closeAbs = 0 ∨ entry = 0 ∨ exec = 0) :
    pricePnl positionSize closeAbs entry exec = .error .invalidInput := by
  unfold pricePnl
  rw [if_pos h]

end Funding

/-! ## Exposure caps (`discovery.rs`) -/

/-- Clauses Discovery.4 and Discovery.5 (discovery.rs:35, :39): a secure leg may carry 25 times
    (position) and 35 times (market) its depth floor, each saturating at `u128::MAX`; a point
    leg gets the secure caps exactly when it is lifted and the sampled caps otherwise. -/
theorem secureCaps_pointCaps (f : Nat) (lift : Bool) :
    secureCaps f = (min (f * 25) U128_MAX, min (f * 35) U128_MAX) ∧
      pointCaps f lift = if lift then secureCaps f else sampledCaps f := ⟨rfl, rfl⟩

/-- Clause Discovery.18 (discovery.rs:115-127, the sampled rule): when a non-point leg is flagged
    sampled and it is combined with another leg (more than one non-point leg, or at least one
    point leg), a non-point leg without a support, or a common window that is inverted or
    shorter than 120 s, is refused with `InvalidInput`; otherwise the common window is the meet
    of the non-point supports. A sampled price is never combined over a window it was not
    measured on. -/
theorem overlap_sampled (legs : List (Support × Bool))
    (hs : ((legs.filter (fun leg => leg.1 != POINT)).length > 1 ∨
        (legs.filter (fun leg => leg.1 != POINT)).length < legs.length) ∧
      (legs.filter (fun leg => leg.1 != POINT)).any (fun leg => leg.2) = true) :
    overlap legs =
      if (legs.filter (fun leg => leg.1 != POINT)).any (fun leg => leg.1.isNone) then
        .error .invalidInput
      else if Discovery.tooShort
          ((legs.filter (fun leg => leg.1 != POINT)).foldl (fun acc leg => meet acc leg.1) none)
        then .error .invalidInput
      else .ok ((legs.filter (fun leg => leg.1 != POINT)).foldl (fun acc leg => meet acc leg.1) none) := by
  have hne : (legs.filter (fun leg => leg.1 != POINT)).length ≠ 0 := by
    intro h0
    rw [List.length_eq_zero_iff] at h0
    rw [h0] at hs
    simp at hs
  have hb : ((decide ((legs.filter (fun leg => leg.1 != POINT)).length > 1) ||
      decide ((legs.filter (fun leg => leg.1 != POINT)).length < legs.length)) &&
      (legs.filter (fun leg => leg.1 != POINT)).any (fun leg => leg.2)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact hs
  unfold overlap
  simp only [hb, Bool.true_and]
  have : ((legs.filter (fun leg => leg.1 != POINT)).length == 0 && !legs.isEmpty) = false := by
    simp [hne]
  rw [if_neg (by simp [this])]
  rfl

/-- Clause Discovery.19 (discovery.rs:116-128, without the sampled rule): when the sampled rule
    does not apply and some leg is not a point, a non-point leg without a support makes the
    whole overlap unsupported (`None`), and otherwise the raw meet of the non-point supports is
    returned, inverted or not. -/
theorem overlap_unsampled (legs : List (Support × Bool))
    (hreal : legs.filter (fun leg => leg.1 != POINT) ≠ [])
    (hs : ¬ (((legs.filter (fun leg => leg.1 != POINT)).length > 1 ∨
        (legs.filter (fun leg => leg.1 != POINT)).length < legs.length) ∧
      (legs.filter (fun leg => leg.1 != POINT)).any (fun leg => leg.2) = true)) :
    overlap legs =
      if (legs.filter (fun leg => leg.1 != POINT)).any (fun leg => leg.1.isNone) then .ok none
      else .ok ((legs.filter (fun leg => leg.1 != POINT)).foldl (fun acc leg => meet acc leg.1) none) := by
  have hne : (legs.filter (fun leg => leg.1 != POINT)).length ≠ 0 := by
    intro h0; exact hreal (List.length_eq_zero_iff.mp h0)
  have hb : ((decide ((legs.filter (fun leg => leg.1 != POINT)).length > 1) ||
      decide ((legs.filter (fun leg => leg.1 != POINT)).length < legs.length)) &&
      (legs.filter (fun leg => leg.1 != POINT)).any (fun leg => leg.2)) = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact hs h
  unfold overlap
  simp only [hb, Bool.false_and]
  have : ((legs.filter (fun leg => leg.1 != POINT)).length == 0 && !legs.isEmpty) = false := by
    simp [hne]
  rw [if_neg (by simp [this])]
  simp

end ColadaEngine.SpecMapSA
