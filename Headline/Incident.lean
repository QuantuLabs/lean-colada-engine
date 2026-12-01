/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Incident

/-!
# Headline theorems on the extracted `candidate_enter_non_oracle_incident_vnext`

Headline theorems on the extracted `candidate_enter_non_oracle_incident_vnext`, from
`Interface.Incident` and the specification of `Spec/Incident.lean`.

Rust source: `accounting/liquidation.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.Incident` gives it.

The theorems take the `Refines` statements of `Interface.Incident` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.deprecated false

namespace Headline.Incident
open Interface.Incident RealSpec.Incident

variable {m : Model}

/-- When the margin encoder returns: after a successful call the market is `CloseOnly` or
    `SafetyOnly` with its incident active, its revision is the same or one more, and no field of
    the margin but its lifecycle, incident flag, incident stamps and revision changes. -/
theorem enter_protective (h : Refines m) (hE : ∀ x, ∃ r, m.encode x = ok r)
    {g : m.M} {s : m.S} {slot exp : Std.U64} {ts : Std.I64} {c : m.M}
    (hx : m.candidate_enter_non_oracle_incident_vnext g s slot ts exp = ok (.Ok c)) :
    closeOrSafety (m.status c) = true ∧ m.active c = true ∧ m.keepI c = m.keepI g ∧
      ((m.rev c).val = (m.rev g).val ∨ (m.rev c).val = (m.rev g).val + 1) := by
  have hs := (h.enter g s slot ts exp hE).ok_spec hx
  obtain ⟨-, -, h3⟩ := enter_ok hs
  cases ha : m.active g
  · have hc := h.enter_new g s slot ts exp c hE hx ha
    obtain ⟨h1, h2, -, -, h5⟩ := h.incident_reads g slot ts
    rcases h3 with ⟨h3, -⟩ | ⟨-, -, -, -, h7, -⟩
    · rw [ha] at h3; cases h3
    · subst hc
      exact ⟨by rw [h1]; rfl, h2, h5, Or.inr h7⟩
  · have hc := h.enter_same g s slot ts exp c hE hx ha
    subst hc
    rcases h3 with ⟨-, h4, -⟩ | ⟨h3, -⟩
    · exact ⟨h4, ha, rfl, Or.inl rfl⟩
    · rw [ha] at h3; cases h3

/-- When the margin encoder returns: a new incident is entered only on a market that was `Active`
    with no incident entered before, at the expected revision, with a slot and a positive time,
    and eligible; the margin is then `SafetyOnly`, stamped with that slot and time, with its
    revision plus one. -/
theorem enter_new_requires (h : Refines m) (hE : ∀ x, ∃ r, m.encode x = ok r)
    {g : m.M} {s : m.S} {slot exp : Std.U64} {ts : Std.I64} {c : m.M}
    (hx : m.candidate_enter_non_oracle_incident_vnext g s slot ts exp = ok (.Ok c))
    (ha : m.active g = false) :
    (m.rev g).val = exp.val ∧ slot.val ≠ 0 ∧ 0 < ts.val ∧ m.status g = .Active ∧
      (m.enteredSlot g).val = 0 ∧ (m.enteredTs g).val = 0 ∧ m.eligible g s = true ∧
      m.status c = .SafetyOnly ∧ m.enteredSlot c = slot ∧ m.enteredTs c = ts ∧
      (m.rev c).val = (m.rev g).val + 1 := by
  have hs := (h.enter g s slot ts exp hE).ok_spec hx
  obtain ⟨h1, h2, h3⟩ := enter_ok hs
  have hc := h.enter_new g s slot ts exp c hE hx ha
  obtain ⟨i1, -, i3, i4, -⟩ := h.incident_reads g slot ts
  rcases h3 with ⟨h3, -⟩ | ⟨-, hf, he, -, hv, -⟩
  · rw [ha] at h3; cases h3
  · simp only [decide_eq_true_eq] at h1 h2
    simp only [Model.fresh, decide_eq_true_eq] at hf
    subst hc
    exact ⟨h1, h2.1, h2.2, hf.1, hf.2.1, hf.2.2, he, i1, i3, i4, hv⟩

/-- A call at a revision other than the margin's is refused with `StateVersionMismatch` (35). -/
theorem enter_stale_refused (h : Refines m) (hE : ∀ x, ∃ r, m.encode x = ok r)
    {g : m.M} {s : m.S} {slot exp : Std.U64} {ts : Std.I64} (hr : (m.rev g).val ≠ exp.val) :
    ∃ e, m.candidate_enter_non_oracle_incident_vnext g s slot ts exp = ok (.Err e) ∧
      m.code e = STATE_VERSION := by
  have hs := h.enter g s slot ts exp hE
  rw [show decide ((m.rev g).val = exp.val) = false from decide_eq_false hr, enter_stale] at hs
  exact hs.spec_err rfl

end Headline.Incident
