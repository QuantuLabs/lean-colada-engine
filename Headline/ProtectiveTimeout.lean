/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.ProtectiveTimeout

/-!
# Headline theorems on the protective settlement timeout

Headline theorems on the protective settlement timeout, from `Interface.ProtectiveTimeout` and
`Spec/ProtectiveTimeout.lean`.

Rust source: `accounting/liquidation.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.ProtectiveTimeout` gives it.

The theorems take the `Refines` statements of `Interface.ProtectiveTimeout` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.ProtectiveTimeout
open Interface.ProtectiveTimeout RealSpec.ProtectiveTimeout

variable {m : Model}

/-- An admitted protective settlement is on a `CloseOnly` or `SafetyOnly` market with an active
    non-oracle incident, at least 43,200 slots and 18,000 seconds after the incident. -/
theorem admitted_after_timeout (h : Refines m) {g : m.Margin} {slot : Std.U64} {now : Std.I64}
    (hx : m.validate_protective_settlement_timeout_vnext g slot now = ok (.Ok ())) :
    (m.spec_status (m.status g) = .closeOnly ∨ m.spec_status (m.status g) = .safetyOnly) ∧
      m.non_oracle_incident_active g = true ∧
      (m.non_oracle_incident_entered_slot g).val + 43200 ≤ slot.val ∧
      (m.non_oracle_incident_entered_unix_ts g).val + 18000 ≤ now.val := by
  have hs := (h.validate g slot now).ok_spec hx
  unfold rule at hs
  split at hs
  next ha =>
    unfold admitted TIMEOUT_SLOTS TIMEOUT_SECS at ha
    simp only [decide_eq_true_eq] at ha
    obtain ⟨h1, h2, h3, h4, -⟩ := ha
    exact ⟨h1, h2, h3, by omega⟩
  next => cases hs

/-- On a `CloseOnly` or `SafetyOnly` market with an active non-oracle incident, a protective
    settlement at least 43,200 slots and 18,000 seconds after the incident is admitted, when the
    time difference is inside `i64`. -/
theorem admitted_when (h : Refines m) {g : m.Margin} {slot : Std.U64} {now : Std.I64}
    (hs : m.spec_status (m.status g) = .closeOnly ∨ m.spec_status (m.status g) = .safetyOnly)
    (hi : m.non_oracle_incident_active g = true)
    (h1 : (m.non_oracle_incident_entered_slot g).val + 43200 ≤ slot.val)
    (h2 : (m.non_oracle_incident_entered_unix_ts g).val + 18000 ≤ now.val)
    (h3 : now.val - (m.non_oracle_incident_entered_unix_ts g).val ≤ 9223372036854775807) :
    m.validate_protective_settlement_timeout_vnext g slot now = ok (.Ok ()) := by
  have ha : admitted (m.spec_status (m.status g)) (m.non_oracle_incident_active g) slot.val
      (m.non_oracle_incident_entered_slot g).val now.val
      (m.non_oracle_incident_entered_unix_ts g).val = true := by
    unfold admitted TIMEOUT_SLOTS TIMEOUT_SECS I64_MAX
    simp only [decide_eq_true_eq]
    exact ⟨hs, hi, h1, by omega, h3⟩
  have hr : rule (m.spec_status (m.status g)) (m.non_oracle_incident_active g) slot.val
      (m.non_oracle_incident_entered_slot g).val now.val
      (m.non_oracle_incident_entered_unix_ts g).val = .ok () := by
    unfold rule
    rw [ite_eq_left ha]
  obtain ⟨v, hv, -⟩ := (h.validate g slot now).spec_ok hr
  cases v
  exact hv

/-- Every refusal answers the code 109 (`ProtectiveSettlementNotEligible`). -/
theorem refused_code (h : Refines m) {g : m.Margin} {slot : Std.U64} {now : Std.I64} {e : m.E}
    (hx : m.validate_protective_settlement_timeout_vnext g slot now = ok (.Err e)) :
    m.code e = 109 := by
  have hs := (h.validate g slot now).err_spec hx
  unfold rule at hs
  split at hs
  next => cases hs
  next => exact (Except.error.inj hs).symm

end Headline.ProtectiveTimeout
