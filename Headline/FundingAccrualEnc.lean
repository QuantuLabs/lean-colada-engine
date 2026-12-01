/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.FundingAccrualEnc
public import Headline.FundingAccrual

/-!
# Headline theorems on `candidate_funding_accrual_vnext` with the solvency encoder it calls

Headline theorems on `candidate_funding_accrual_vnext` with the solvency encoder it calls
(`Interface.FundingAccrualEnc`): the accrual returns on every account, premium and target slot,
and the statements of `Headline/FundingAccrual.lean` that assumed that the encoder returns hold
with no hypothesis on the encoder's answer.

Rust source: `accounting/solvency.rs` and `state/accounts.rs` under `programs/engine/src` at commit
d8a4d29f, as `Interface.FundingAccrualEnc` gives it.

The theorems take the `Refines` statements of `Interface.FundingAccrualEnc` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.FundingAccrualEnc
open Interface.FundingAccrualEnc RealSpec.FundingAccrualM
open RealSpec.SolvencyCheck (INVALID_DATA)
open RealSpec.ValidateLive (validateLive)

variable {m : Model}

/-- `accrual` reads whether the encoder returned bytes, not the bytes. -/
theorem accrual_bytes {B : Type} (b : B) (s : Sol) (premium : Int) (target : Nat) :
    accrual (.ok b : Except Nat B) s premium target =
      accrual (.ok () : Except Nat Unit) s premium target := by
  unfold accrual validateLive RealSpec.SolvencyCheck.identityShape
  by_cases hr : s.live.ready <;> by_cases hi : s.obs.identity <;> simp [hr, hi]

/-- On an account the encoder accepts, `Model.answer` is `accrual` with an encoder that returns. -/
theorem answer_valid {s : m.S} (hv : m.valid s = true) (premium : Int) (target : Nat) :
    m.answer s premium target = accrual (.ok () : Except Nat Unit) (m.sol s) premium target := by
  simp [Model.answer, hv]

/-- The encoder returns on every account. -/
theorem encode_total (h : Refines m) (s : m.S) : ∃ y, m.encode s = ok y := by
  cases hv : m.valid s
  · obtain ⟨e, he, -⟩ := h.encode_err s hv
    exact ⟨_, he⟩
  · obtain ⟨b, hb⟩ := h.encode_ok s hv
    exact ⟨_, hb⟩

/-- On every account, premium and target slot, the accrual returns (it never panics) and answers
    as `Model.answer`: `accrual` of `Spec/FundingAccrualM.lean` on an account the encoder accepts,
    `InvalidAccountData` on the others. -/
theorem answer (h : Refines m) (s : m.S) (premium : Std.I64) (target : Std.U64) :
    Interface.Refines m.code (m.candidate_funding_accrual_vnext s premium target) m.cand
      (m.answer s premium.val target.val) := by
  cases hv : m.valid s
  · obtain ⟨e, he, hc⟩ := h.encode_err s hv
    have hr := h.base.funding_accrual s premium target _ he
    have ha : accrual (m.toModel.encR (.Err e)) (m.sol s) premium.val target.val =
        .error INVALID_DATA := by
      rw [← hc]
      rfl
    rw [ha] at hr
    simpa [Model.answer, hv] using hr
  · obtain ⟨b, hb⟩ := h.encode_ok s hv
    have hr := h.base.funding_accrual s premium target _ hb
    rw [show m.toModel.encR (.Ok b) = .ok b from rfl, accrual_bytes] at hr
    rw [answer_valid hv]
    exact hr

/-- The accrual returns on every account, premium and target slot. -/
theorem returns (h : Refines m) (s : m.S) (premium : Std.I64) (target : Std.U64) :
    ∃ r, m.candidate_funding_accrual_vnext s premium target = ok r := by
  obtain ⟨r, hr, -⟩ := answer h s premium target
  exact ⟨r, hr⟩

/-- An account the encoder refuses (one `validate_intrinsic` refuses, or whose last joint
    observation `validate_common` refuses) is refused with `InvalidAccountData`, whatever the
    premium and the target slot. -/
theorem invalid_refused (h : Refines m) {s : m.S} (hv : m.valid s = false) (premium : Std.I64)
    (target : Std.U64) :
    ∃ e, m.candidate_funding_accrual_vnext s premium target = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  obtain ⟨e, he, hc⟩ := h.encode_err s hv
  exact Interface.Refines.spec_err (h.base.funding_accrual s premium target _ he)
    (by rw [← hc]; rfl)

/-- The accrual returns a candidate only on an account the encoder accepts. -/
theorem ok_valid (h : Refines m) {s : m.S} {premium : Std.I64} {target : Std.U64} {c : m.C}
    (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Ok c)) :
    m.valid s = true := by
  cases hv : m.valid s
  · obtain ⟨e, he, -⟩ := invalid_refused h hv premium target
    rw [he] at hc
    cases Result.ok_injective hc
  · rfl

/-- A candidate the accrual returns comes from an account the encoder accepts, and is `accrual`
    on the account with an encoder that returns. -/
theorem candidate (h : Refines m) {s : m.S} {premium : Std.I64} {target : Std.U64} {c : m.C}
    (hc : m.candidate_funding_accrual_vnext s premium target = ok (.Ok c)) :
    m.valid s = true ∧
      accrual (.ok () : Except Nat Unit) (m.sol s) premium.val target.val = .ok (m.cand c) := by
  have hv := ok_valid h hc
  have hr := answer h s premium target
  rw [answer_valid hv] at hr
  exact ⟨hv, Interface.Refines.ok_spec hr hc⟩

/-- On an account the encoder accepts, when the live check refuses, the accrual is refused with
    the code of the live check. -/
theorem refuses_live (h : Refines m) {s : m.S} (hv : m.valid s = true) (premium : Std.I64)
    (target : Std.U64) {k : Nat}
    (hl : validateLive (.ok () : Except Nat Unit) (m.sol s).live (m.sol s).obs = .error k) :
    ∃ e, m.candidate_funding_accrual_vnext s premium target = ok (.Err e) ∧ m.code e = k := by
  have hr := answer h s premium target
  rw [answer_valid hv] at hr
  exact Interface.Refines.spec_err hr (accrual_refuses_live hl)

/-- On an account the encoder accepts and the live check accepts, an account with a last accrual
    slot of 0, a remainder out of its range or a target before the last accrual slot is refused
    with `InvalidAccountData`. -/
theorem refuses_state (h : Refines m) {s : m.S} (hv : m.valid s = true) (premium : Std.I64)
    (target : Std.U64)
    (hl : validateLive (.ok () : Except Nat Unit) (m.sol s).live (m.sol s).obs = .ok ())
    (hc : (m.sol s).last = 0 ∨ inRange (m.sol s).remainder = false ∨
      target.val < (m.sol s).last) :
    ∃ e, m.candidate_funding_accrual_vnext s premium target = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  have hr := answer h s premium target
  rw [answer_valid hv] at hr
  exact Interface.Refines.spec_err hr (accrual_refuses_state hl hc)

end Headline.FundingAccrualEnc
