/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Margin

/-!
# Headline theorems on the extracted margin functions

Headline theorems on the extracted margin functions, from `Interface.Margin` and the
specification `Spec/MarginM.lean`.

Rust source: `margin.rs` under `programs/engine/src` at commit 8f7606dd, as `Interface.Margin` gives
it.

The theorems take the `Refines` statements of `Interface.Margin` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Margin
open Interface.Margin ColadaEngineM

variable {m : Model}

theorem ceil_rounds_up {n b r : Nat} (h : marginRequirementCeil n b = .ok r) :
    n * b ≤ r * 10000 ∧ r * 10000 < n * b + 10000 := by
  unfold marginRequirementCeil at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        generalize n * b = X
        omega

/-- When `margin_requirement_ceil` answers `r`, `r` is the margin owed rounded up to the next
    atom: `notional · bps ≤ r · 10⁴ < notional · bps + 10⁴`. -/
theorem margin_ceiling (h : Refines m) {notional r : Std.U64} {bps : Std.U16}
    (hx : m.margin_requirement_ceil notional bps = ok (.Ok r)) :
    notional.val * bps.val ≤ r.val * 10000 ∧ r.val * 10000 < notional.val * bps.val + 10000 := by
  have hs := Interface.Refines.ok_spec (h.margin_requirement_ceil notional bps) hx
  cases hc : marginRequirementCeil notional.val bps.val with
  | error e => rw [hc] at hs; cases hs
  | ok w =>
    rw [hc] at hs
    have hw : w = r.val := Except.ok.inj hs
    subst hw
    exact ceil_rounds_up hc

/-- `validate_requested_initial_margin` accepts a requested initial margin exactly when it is the
    market's, or at least the market's and at most 5000 bps (50 %). -/
theorem validate_accepts (h : Refines m) (requested market : Std.U16) :
    (∃ u, m.validate_requested_initial_margin requested market = ok (.Ok u)) ↔
      (requested.val = market.val ∨ (market.val ≤ requested.val ∧ requested.val ≤ 5000)) := by
  obtain ⟨r, hr, hrs⟩ := h.validate_requested_initial_margin requested market
  rw [hr]
  unfold validateRequestedInitialMargin at hrs
  split at hrs
  · rename_i hc
    cases r with
    | Ok u => cases hrs
    | Err e =>
      constructor
      · rintro ⟨u, hu⟩
        cases Result.ok_injective hu
      · intro hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        omega
  · rename_i hc
    cases r with
    | Ok u =>
      refine ⟨fun _ => ?_, fun _ => ⟨u, rfl⟩⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, not_or,
        not_and_or, Decidable.not_not, not_lt] at hc
      omega
    | Err e => cases hrs

end Headline.Margin
