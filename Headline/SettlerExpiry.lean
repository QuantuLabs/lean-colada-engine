/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SettlerExpiry

/-!
# Headline theorems on the extracted `candidate_reclassify_frozen_settler_rewards`

Headline theorems on the extracted `candidate_reclassify_frozen_settler_rewards`, from
`Interface.SettlerExpiry` and the specification of `Spec/SettlerExpiry.lean`.

Rust source: `accounting/liquidation.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.SettlerExpiry` gives it.

The theorems take the `Refines` statements of `Interface.SettlerExpiry` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SettlerExpiry
open Interface.SettlerExpiry RealSpec.SettlerExpiry

variable {m : Model}

/-- When the encoder returns: a successful reclassification was made on the margin's own market,
    once the market was settled and its terminal claims ready, with some settler reward atoms
    pending; the creator surplus is exactly those atoms, never more; the margin after it has none
    pending, the next epoch and the next revision, and every other field of the margin. -/
theorem reclassify_hands_pending (h : Refines m) (hE : ∀ x, ∃ r, m.encode x = ok r) {g : m.M}
    {s : m.S} {c : m.C} (hx : m.candidate_reclassify_frozen_settler_rewards g s = ok (.Ok c)) :
    m.same g s = true ∧ m.ready g s = true ∧ 0 < (m.pending g).val ∧
    (m.surplus c).val = (m.pending g).val ∧ (m.pending (m.margin c)).val = 0 ∧
    (m.epoch (m.margin c)).val = (m.epoch g).val + 1 ∧
    (m.rev (m.margin c)).val = (m.rev g).val + 1 ∧ m.idM (m.margin c) = m.idM g := by
  have hs := (h.reclassify g s hE).ok_spec hx
  unfold Model.rdC at hs
  obtain ⟨a1, a2, a3, -, -, a6, a7, a8, a9⟩ := reclassify_ok hs
  simp only [Model.rdM] at a3 a6 a7 a8 a9
  refine ⟨a1, a2, a3, a6, a7, a8, a9, ?_⟩
  rw [h.reclassify_next g s c hE hx]
  exact h.next_keeps g

set_option linter.deprecated false in
/-- When the encoder returns: a reclassification between a margin and a solvency account of
    another market, incarnation, collateral descriptor or descriptor hash is refused with
    `CollateralProfileMismatch` (73); on the same market, a reclassification with no settler
    reward atoms pending is refused with `OperationSequenceMismatch` (75). -/
theorem reclassify_refused (h : Refines m) (hE : ∀ x, ∃ r, m.encode x = ok r) (g : m.M)
    (s : m.S) :
    (m.same g s = false → ∃ e, m.candidate_reclassify_frozen_settler_rewards g s = ok (.Err e) ∧
      m.code e = 73) ∧
    (m.same g s = true → (m.pending g).val = 0 →
      ∃ e, m.candidate_reclassify_frozen_settler_rewards g s = ok (.Err e) ∧ m.code e = 75) := by
  have hr := h.reclassify g s hE
  refine ⟨fun hs => hr.spec_err ?_, fun hs hp => hr.spec_err ?_⟩
  · unfold reclassify; rw [if_pos hs]; rfl
  · unfold reclassify
    rw [if_neg (by rw [hs]; decide), if_pos (Or.inr (by simp only [Model.rdM]; exact hp))]
    rfl

end Headline.SettlerExpiry
