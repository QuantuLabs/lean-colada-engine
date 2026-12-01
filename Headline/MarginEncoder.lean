/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.MarginEncoder
public import Headline.SettlerExpiry
public import Headline.Incident

/-!
# Headline theorems on the settler reward reclassification and the incident with their encoder

Headline theorems on the extracted `candidate_reclassify_frozen_settler_rewards` and
`candidate_enter_non_oracle_incident_vnext` (programs/engine at commit d8a4d29f), from
`Interface.MarginEncoder`: their answers, and the headline theorems of
`Headline/SettlerExpiry.lean` and `Headline/Incident.lean`, with no hypothesis on the margin
encoder.

Rust source: `state/accounts.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.MarginEncoder` gives it.

The theorems take the `Refines` statements of `Interface.MarginEncoder` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.MarginEncoder
open Interface.MarginEncoder

section Settler
open Interface.SettlerExpiry RealSpec.SettlerExpiry

variable {m : Interface.SettlerExpiry.Model}

/-- On every margin and solvency account, the reclassification answers as `reclassify` of the
    fields read, with the encoder's answers on the margin and on the margin after. -/
theorem reclassify_answer (h : SettlerRefines m) (g : m.M) (s : m.S) :
    Interface.Refines m.code (m.candidate_reclassify_frozen_settler_rewards g s) m.rdC
      (reclassify (m.rdM g) (m.same g s) (m.ready g s) (m.encC g) (m.encC (m.next g))) :=
  h.base.reclassify g s h.encode

/-- A successful reclassification was made on the margin's own market, once the market was
    settled and its terminal claims ready, with some settler reward atoms pending; the creator
    surplus is exactly those atoms, never more; the margin after it has none pending, the next
    epoch and the next revision, and every other field of the margin. -/
theorem reclassify_hands_pending (h : SettlerRefines m) {g : m.M} {s : m.S} {c : m.C}
    (hx : m.candidate_reclassify_frozen_settler_rewards g s = ok (.Ok c)) :
    m.same g s = true ∧ m.ready g s = true ∧ 0 < (m.pending g).val ∧
    (m.surplus c).val = (m.pending g).val ∧ (m.pending (m.margin c)).val = 0 ∧
    (m.epoch (m.margin c)).val = (m.epoch g).val + 1 ∧
    (m.rev (m.margin c)).val = (m.rev g).val + 1 ∧ m.idM (m.margin c) = m.idM g :=
  Headline.SettlerExpiry.reclassify_hands_pending h.base h.encode hx

/-- A reclassification between a margin and a solvency account of another market, incarnation,
    collateral descriptor or descriptor hash is refused with `CollateralProfileMismatch` (73); on
    the same market, a reclassification with no settler reward atoms pending is refused with
    `OperationSequenceMismatch` (75). -/
theorem reclassify_refused (h : SettlerRefines m) (g : m.M) (s : m.S) :
    (m.same g s = false → ∃ e, m.candidate_reclassify_frozen_settler_rewards g s = ok (.Err e) ∧
      m.code e = 73) ∧
    (m.same g s = true → (m.pending g).val = 0 →
      ∃ e, m.candidate_reclassify_frozen_settler_rewards g s = ok (.Err e) ∧ m.code e = 75) :=
  Headline.SettlerExpiry.reclassify_refused h.base h.encode g s

end Settler

section Incident
open Interface.Incident RealSpec.Incident

variable {m : Interface.Incident.Model}

/-- On every input, the entry answers, read as the revision of the margin it returns, as `enter`
    of the tests the Rust makes, with the encoder's answer on the margin with its incident. -/
theorem enter_answer (h : IncidentRefines m) (g : m.M) (s : m.S) (slot : Std.U64) (ts : Std.I64)
    (exp : Std.U64) :
    Interface.Refines m.code (m.candidate_enter_non_oracle_incident_vnext g s slot ts exp)
      (fun c => (m.rev c).val)
      (enter (decide ((m.rev g).val = exp.val)) (decide (slot.val ≠ 0 ∧ 0 < ts.val)) (m.active g)
        (closeOrSafety (m.status g)) (m.fresh g) (m.eligible g s) (m.rev g).val
        (Interface.SettlerExpiry.encAnswer m.code (m.encode (m.incident g slot ts)))) :=
  h.base.enter g s slot ts exp h.encode

/-- After a successful call the market is `CloseOnly` or `SafetyOnly` with its incident active,
    its revision is the same or one more, and no field of the margin but its lifecycle, incident
    flag, incident stamps and revision changes. -/
theorem enter_protective (h : IncidentRefines m)
    {g : m.M} {s : m.S} {slot exp : Std.U64} {ts : Std.I64} {c : m.M}
    (hx : m.candidate_enter_non_oracle_incident_vnext g s slot ts exp = ok (.Ok c)) :
    closeOrSafety (m.status c) = true ∧ m.active c = true ∧ m.keepI c = m.keepI g ∧
      ((m.rev c).val = (m.rev g).val ∨ (m.rev c).val = (m.rev g).val + 1) :=
  Headline.Incident.enter_protective h.base h.encode hx

/-- A new incident is entered only on a market that was `Active` with no incident entered before,
    at the expected revision, with a slot and a positive time, and eligible; the margin is then
    `SafetyOnly`, stamped with that slot and time, with its revision plus one. -/
theorem enter_new_requires (h : IncidentRefines m)
    {g : m.M} {s : m.S} {slot exp : Std.U64} {ts : Std.I64} {c : m.M}
    (hx : m.candidate_enter_non_oracle_incident_vnext g s slot ts exp = ok (.Ok c))
    (ha : m.active g = false) :
    (m.rev g).val = exp.val ∧ slot.val ≠ 0 ∧ 0 < ts.val ∧ m.status g = .Active ∧
      (m.enteredSlot g).val = 0 ∧ (m.enteredTs g).val = 0 ∧ m.eligible g s = true ∧
      m.status c = .SafetyOnly ∧ m.enteredSlot c = slot ∧ m.enteredTs c = ts ∧
      (m.rev c).val = (m.rev g).val + 1 :=
  Headline.Incident.enter_new_requires h.base h.encode hx ha

/-- A call at a revision other than the margin's is refused with `StateVersionMismatch` (35). -/
theorem enter_stale_refused (h : IncidentRefines m)
    {g : m.M} {s : m.S} {slot exp : Std.U64} {ts : Std.I64} (hr : (m.rev g).val ≠ exp.val) :
    ∃ e, m.candidate_enter_non_oracle_incident_vnext g s slot ts exp = ok (.Err e) ∧
      m.code e = STATE_VERSION :=
  Headline.Incident.enter_stale_refused h.base h.encode hr

end Incident

end Headline.MarginEncoder
