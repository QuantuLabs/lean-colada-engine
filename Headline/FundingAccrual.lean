/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.FundingAccrual
public import Props.FundingAccrual
public import Headline.Funding

/-!
# Headline theorems on the extracted `candidate_funding_accrual_vnext`

Headline theorems on the extracted `candidate_funding_accrual_vnext` (programs/engine at commit
d8a4d29f), from `Interface.FundingAccrual` and the properties in `Props/FundingAccrual.lean`.
The statements about a returned candidate or a returned refusal carry no hypothesis on the
encoder; the statements that the accrual returns a refusal assume that the encoder returns on
the account.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.FundingAccrual` gives it.

The theorems take the `Refines` statements of `Interface.FundingAccrual` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.FundingAccrual
open Interface.FundingAccrual RealSpec.FundingAccrualM ColadaEngineM.Funding
open RealSpec.SolvencyCheck (INVALID_DATA)
open RealSpec.ValidateLive (validateLive)

variable {m : Model}

/-- A candidate the accrual returns is the specification's answer on the account, for the answer
    the encoder gives on it. -/
theorem candidate (h : Refines m) {s : m.S} {premium : Std.I64} {target : Std.U64} {c : m.C}
    (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Ok c)) :
    ∃ y, m.encode s = ok y ∧
      accrual (m.encR y) (m.sol s) premium.val target.val = .ok (m.cand c) := by
  obtain ⟨y, hy⟩ := h.encodes s premium target _ hc
  exact ⟨y, hy, Interface.Refines.ok_spec (h.funding_accrual s premium target y hy) hc⟩

/-- A refusal the accrual returns carries the code of the specification's refusal on the account,
    for the answer the encoder gives on it. -/
theorem refusal_code (h : Refines m) {s : m.S} {premium : Std.I64} {target : Std.U64} {e : m.E}
    (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Err e)) :
    ∃ y, m.encode s = ok y ∧
      accrual (m.encR y) (m.sol s) premium.val target.val = .error (m.code e) := by
  obtain ⟨y, hy⟩ := h.encodes s premium target _ hc
  exact ⟨y, hy, Interface.Refines.err_spec (h.funding_accrual s premium target y hy) hc⟩

/-- The accrual moves the funding index by the funding index step: the rate is the closed-form
    rate of the premium, and the candidate's index, last accrual slot, remainder and change flag
    are those of the step from the account's index and remainder over the slots from the last
    accrual slot to the target; the revision grows by 1 when the step changed the state. -/
theorem index_moves_by_step (h : Refines m) {s : m.S} {premium : Std.I64} {target : Std.U64}
    {c : m.C} (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Ok c)) :
    fundingRate premium.val = .ok (rateClosed premium.val) ∧
      ∃ st, indexStep (m.sol s).index (m.sol s).remainder (m.sol s).last
          (target.val - (m.sol s).last) (rateClosed premium.val) = .ok st ∧
        (m.cand c).index = st.index ∧ (m.cand c).last = st.lastSlot ∧
        (m.cand c).remainder = st.carry ∧ (m.cand c).changed = st.changed ∧
        (m.cand c).revision = (m.sol s).revision + (if st.changed then 1 else 0) := by
  obtain ⟨y, -, ha⟩ := candidate h hc
  have hp := Headline.Funding.i64_in premium
  obtain ⟨-, -, -, -, st, hs, -, e1, e2, e3, e4, e5⟩ := accrual_ok hp ha
  exact ⟨fundingRate_closed _ hp, st, hs, e1, e2, e3, e4, e5⟩

/-- The accrual conserves funding: `index · 9000 + remainder` grows by exactly the funding rate of
    the premium times the slots from the last accrual slot to the target; the last accrual slot
    becomes the target, and the remainder stays between -8999 and 8999. -/
theorem funding_conserved (h : Refines m) {s : m.S} {premium : Std.I64} {target : Std.U64}
    {c : m.C} (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Ok c)) :
    (m.cand c).index * 9000 + (m.cand c).remainder =
        (m.sol s).index * 9000 + (m.sol s).remainder +
          rateClosed premium.val * ((target.val - (m.sol s).last : Nat) : Int) ∧
      (m.cand c).last = target.val ∧ -8999 ≤ (m.cand c).remainder ∧
      (m.cand c).remainder ≤ 8999 := by
  obtain ⟨y, -, ha⟩ := candidate h hc
  exact accrual_conserves (Headline.Funding.i64_in premium) ha

/-- The funding the accrual moves has the sign of the premium, is 0 inside the 0.05 % deadband,
    and is at most the rate cap times the elapsed slots in absolute value. -/
theorem funding_follows_premium (h : Refines m) {s : m.S} {premium : Std.I64}
    {target : Std.U64} {c : m.C}
    (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Ok c)) :
    (0 ≤ premium.val →
        (m.sol s).index * 9000 + (m.sol s).remainder ≤
            (m.cand c).index * 9000 + (m.cand c).remainder) ∧
      (premium.val ≤ 0 →
        (m.cand c).index * 9000 + (m.cand c).remainder ≤
            (m.sol s).index * 9000 + (m.sol s).remainder) ∧
      (premium.val.natAbs < 2147480 →
        (m.cand c).index * 9000 + (m.cand c).remainder =
            (m.sol s).index * 9000 + (m.sol s).remainder) ∧
      (m.cand c).index * 9000 + (m.cand c).remainder ≤
        (m.sol s).index * 9000 + (m.sol s).remainder +
          RATE_CAP * ((target.val - (m.sol s).last : Nat) : Int) ∧
      (m.sol s).index * 9000 + (m.sol s).remainder -
          RATE_CAP * ((target.val - (m.sol s).last : Nat) : Int) ≤
        (m.cand c).index * 9000 + (m.cand c).remainder := by
  obtain ⟨y, -, ha⟩ := candidate h hc
  exact accrual_follows_premium (Headline.Funding.i64_in premium) ha

/-- The accrual changes the funding state exactly when the target is after the last accrual slot,
    and the revision grows by 1 exactly then. -/
theorem revision_on_change (h : Refines m) {s : m.S} {premium : Std.I64} {target : Std.U64}
    {c : m.C} (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Ok c)) :
    (m.cand c).changed = decide ((m.sol s).last < target.val) ∧
      (m.cand c).revision = (m.sol s).revision +
          (if (m.sol s).last < target.val then 1 else 0) := by
  obtain ⟨y, -, ha⟩ := candidate h hc
  exact accrual_changed (Headline.Funding.i64_in premium) ha

/-- At the last accrual slot the accrual keeps the funding state and the revision. -/
theorem same_slot_keeps (h : Refines m) {s : m.S} {premium : Std.I64} {target : Std.U64}
    {c : m.C} (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Ok c))
    (ht : target.val = (m.sol s).last) :
    (m.cand c).index = (m.sol s).index ∧ (m.cand c).remainder = (m.sol s).remainder ∧
      (m.cand c).last = (m.sol s).last ∧ (m.cand c).changed = false ∧
      (m.cand c).revision = (m.sol s).revision := by
  obtain ⟨y, -, ha⟩ := candidate h hc
  rw [ht] at ha
  exact accrual_same_slot (Headline.Funding.i64_in premium) ha

/-- When the encoder returns on the account and the live check refuses, the accrual is refused
    with the code of the live check. -/
theorem refuses_live (h : Refines m) (s : m.S) (premium : Std.I64) (target : Std.U64)
    {y : core.result.Result m.B m.E} {k : Nat} (hy : m.encode s = ok y)
    (hv : validateLive (m.encR y) (m.sol s).live (m.sol s).obs = .error k) :
    ∃ e, m.candidate_funding_accrual_vnext s premium target = ok (.Err e) ∧ m.code e = k :=
  Interface.Refines.spec_err (h.funding_accrual s premium target y hy) (accrual_refuses_live hv)

/-- When the encoder returns on the account and the live check accepts it, an account with a last
    accrual slot of 0, a remainder out of its range or a target before the last accrual slot is
    refused with `InvalidAccountData`. -/
theorem refuses_state (h : Refines m) (s : m.S) (premium : Std.I64) (target : Std.U64)
    {y : core.result.Result m.B m.E} {v : m.B} (hy : m.encode s = ok y)
    (hv : validateLive (m.encR y) (m.sol s).live (m.sol s).obs = .ok v)
    (hc : (m.sol s).last = 0 ∨ inRange (m.sol s).remainder = false ∨ target.val < (m.sol s).last) :
    ∃ e, m.candidate_funding_accrual_vnext s premium target = ok (.Err e) ∧
      m.code e = INVALID_DATA :=
  Interface.Refines.spec_err (h.funding_accrual s premium target y hy)
    (accrual_refuses_state hv hc)

end Headline.FundingAccrual
