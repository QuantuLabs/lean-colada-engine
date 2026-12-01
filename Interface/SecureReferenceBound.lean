/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.AccountChecks
public import Interface.SecureStep

/-!
# The stored secure reference stays inside the premises of the step and the breaker

`Interface.SecureStep.Refines` states the reference step (`secure_reference_step`, `secure.rs:31`
under programs/engine/src, program commit 5b65de6c; `secure_reference_step_at`, `:41`) for a
reference price at most `P_MAX_Q32` (`step_at` also at a rate below `2^55`) and the breaker
(`secure_breaker_allows_open`, `:114`; `secure_breaker_allows_open_sides`, `:118`) for a
reference price below `2^114`. The reference the engine steps is the one stored in
`MarketSolvencyVNext` (`state/accounts.rs`): the account is read by `decode`, which ends with
`validate_intrinsic`, and written by `encode`, which starts with it; `validate_intrinsic`
refuses a present reference whose price is neither zero nor in
`[SECURE_ONE_Q32, SECURE_P_MAX_Q32]`.

For every model of the codec, of its checks and of the step:
- `solvencyOk_secure_le`: a reference in fields that pass `SolvencyOk` has its price at most
  `P_MAX_Q32`;
- `decode_secure_le`, `encode_secure_le`: so has the reference of every account the decoder
  returns and of every account the encoder writes;
- `step_le`, `step_at_le`: the step from such a reference returns a reference whose price is
  again at most `P_MAX_Q32`;
- `breaker_premise`: a price at most `P_MAX_Q32` is below `2^114`;
- `decoded_in_domain`: from the stored reference of a decoded account, the step returns the
  reference of the specification and the breaker on the stepped price the answer of the
  specification.

No extracted body.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SecureReferenceBound
open RealSpec.SecureCandidateM (P_MAX_Q32 candidateStep candidateStepAt candidateStepAt_props
  breakerAllowsOpen RATE_BPS_PER_HOUR)
open Interface.SolvencyCodec (Model Fields SecureFields DecodeRefines EncodeRefines)
open Interface.AccountChecks (SolvencyOk SolvencyChecksRefines)

/-- The left side of a true conjunction is true. -/
theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact h

/-- The right side of a true conjunction is true. -/
theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact h

/-- The test of `validate_intrinsic` on a present secure reference, over its Boolean parts: when
    it passes, the price is zero (`a`) or at most `SECURE_P_MAX_Q32` (`B`). -/
theorem secure_test (n u a b c A B C : Bool)
    (h : (!(n || (u != (a && b && c)) || (!(a && b && c) && (!(A && B) || C)))) = true) :
    a = true ∨ B = true := by
  revert h
  revert n u a b c A B C
  decide

/-- A secure reference stored in fields that pass `SolvencyOk` has its price at most
    `P_MAX_Q32`. -/
theorem solvencyOk_secure_le (f : Fields) (r : SecureFields)
    (hs : f.secure_reference = some r) (h : SolvencyOk f = true) :
    r.ref_q32.val ≤ P_MAX_Q32 := by
  unfold SolvencyOk at h
  simp only [hs] at h
  have c7 := band_right (band_left (band_left h))
  have hP : P_MAX_Q32 = (2 ^ 64 - 1) * 2 ^ 32 := rfl
  rcases secure_test _ _ _ _ _ _ _ _ c7 with ha | hb
  · have h0 : r.ref_q32.val = 0 := beq_iff_eq.mp ha
    omega
  · rw [hP]
    exact of_decide_eq_true hb

/-- `validate_intrinsic` accepts only fields that pass `SolvencyOk`. -/
theorem solvencyOk_of_valid {m : Model} (hc : SolvencyChecksRefines m) (s : m.S)
    (h : m.validate_intrinsic s = ok (.Ok ())) : SolvencyOk (m.fields s) = true := by
  cases hb : SolvencyOk (m.fields s)
  · obtain ⟨e, he, -⟩ := (hc.validate_intrinsic s).2 hb
    rw [h] at he
    cases Result.ok_injective he
  · rfl

/-- Every account the decoder returns: its secure reference, when present, has its price at
    most `P_MAX_Q32`. -/
theorem decode_secure_le {m : Model} (hd : DecodeRefines m) (hc : SolvencyChecksRefines m)
    (b : Slice Std.U8) (s : m.S) (r : SecureFields) (h : m.decode b = ok (.Ok s))
    (hs : (m.fields s).secure_reference = some r) : r.ref_q32.val ≤ P_MAX_Q32 := by
  obtain ⟨y, hy, hm⟩ := hd.decode b
  rw [h] at hy
  have hy' := Result.ok_injective hy
  subst hy'
  obtain ⟨-, hv, -⟩ := hm
  exact solvencyOk_secure_le _ r hs (solvencyOk_of_valid hc s hv)

/-- Every account the encoder writes: its secure reference, when present, has its price at
    most `P_MAX_Q32`. -/
theorem encode_secure_le {m : Model} (he : EncodeRefines m) (hc : SolvencyChecksRefines m)
    (s : m.S) (a : Array Std.U8 768#usize) (r : SecureFields) (h : m.encode s = ok (.Ok a))
    (hs : (m.fields s).secure_reference = some r) : r.ref_q32.val ≤ P_MAX_Q32 := by
  by_cases hv : m.validate_intrinsic s = ok (.Ok ()) ∧ m.validate_common (m.jo s) = ok (.Ok ())
  · exact solvencyOk_secure_le _ r hs (solvencyOk_of_valid hc s hv.1)
  · obtain ⟨e, he', -⟩ := he.encode_err s hv
    rw [h] at he'
    cases Result.ok_injective he'

/-- A `u64` value is at most `2^64 - 1`. -/
theorem u64_le (x : Std.U64) : x.val ≤ 2 ^ 64 - 1 := by
  have hx : x.val < 2 ^ 64 := by have h := x.hBounds; simpa [UScalarTy.numBits] using h
  omega

/-- From a reference whose price is at most `P_MAX_Q32`, the step returns the reference of
    `candidateStep`, whose price is again at most `P_MAX_Q32`. -/
theorem step_le {m : SecureStep.Model} (hm : SecureStep.Refines m) (r : m.Ref)
    (p slot : Std.U64) (unix : Std.I64) (mode : m.Mode) (hr : (m.ref_q32 r).val ≤ P_MAX_Q32) :
    ∃ r', m.step r p slot unix mode = ok r' ∧
      m.ref r' = candidateStep (m.ref r) p.val slot.val unix.val (m.mode mode) ∧
      (m.ref_q32 r').val ≤ P_MAX_Q32 := by
  obtain ⟨r', h1, h2⟩ := hm.step r p slot unix mode hr
  refine ⟨r', h1, h2, ?_⟩
  have hx := (candidateStepAt_props RATE_BPS_PER_HOUR (m.ref r) p.val slot.val unix.val
    (m.mode mode) hr (u64_le p)).1.2.2.2.2
  have e : (m.ref_q32 r').val = (m.ref r').refQ32 := rfl
  rw [e, h2]
  exact hx

/-- At a rate below `2^55`, from a reference whose price is at most `P_MAX_Q32`, `step_at`
    returns the reference of `candidateStepAt`, whose price is again at most `P_MAX_Q32`. -/
theorem step_at_le {m : SecureStep.Model} (hm : SecureStep.Refines m) (rate : Std.U128)
    (r : m.Ref) (p slot : Std.U64) (unix : Std.I64) (mode : m.Mode) (hrate : rate.val < 2 ^ 55)
    (hr : (m.ref_q32 r).val ≤ P_MAX_Q32) :
    ∃ r', m.step_at rate r p slot unix mode = ok r' ∧
      m.ref r' = candidateStepAt rate.val (m.ref r) p.val slot.val unix.val (m.mode mode) ∧
      (m.ref_q32 r').val ≤ P_MAX_Q32 := by
  obtain ⟨r', h1, h2⟩ := hm.step_at rate r p slot unix mode hrate hr
  refine ⟨r', h1, h2, ?_⟩
  have hx := (candidateStepAt_props rate.val (m.ref r) p.val slot.val unix.val
    (m.mode mode) hr (u64_le p)).1.2.2.2.2
  have e : (m.ref_q32 r').val = (m.ref r').refQ32 := rfl
  rw [e, h2]
  exact hx

/-- A price at most `P_MAX_Q32` is below `2^114`, the premise of the breaker. -/
theorem breaker_premise (x : Nat) (h : x ≤ P_MAX_Q32) : x < 2 ^ 114 := by
  have hP : P_MAX_Q32 = (2 ^ 64 - 1) * 2 ^ 32 := rfl
  omega

/-- From the stored secure reference of every account the decoder returns, read by the step
    model as a reference with the same price: the step returns the reference of
    `candidateStep`, and the breaker on the stepped price returns the answer of
    `breakerAllowsOpen`. -/
theorem decoded_in_domain {mc : Model} {ms : SecureStep.Model} (hd : DecodeRefines mc)
    (hc : SolvencyChecksRefines mc) (hs : SecureStep.Refines ms) (b : Slice Std.U8) (s : mc.S)
    (r : SecureFields) (h : mc.decode b = ok (.Ok s))
    (hsr : (mc.fields s).secure_reference = some r) (x : ms.Ref)
    (hx : ms.ref_q32 x = r.ref_q32) (p slot : Std.U64) (unix : Std.I64) (mode : ms.Mode)
    (q : Std.U64) (buy : Bool) :
    ∃ x', ms.step x p slot unix mode = ok x' ∧
      ms.ref x' = candidateStep (ms.ref x) p.val slot.val unix.val (ms.mode mode) ∧
      ms.breaker q (ms.ref_q32 x') buy = ok (breakerAllowsOpen q.val (ms.ref_q32 x').val buy) := by
  have hb : (ms.ref_q32 x).val ≤ P_MAX_Q32 := by
    rw [hx]
    exact decode_secure_le hd hc b s r h hsr
  obtain ⟨x', h1, h2, h3⟩ := step_le hs x p slot unix mode hb
  exact ⟨x', h1, h2, hs.breaker q _ buy (breaker_premise _ h3)⟩

/-- The premise of `step_at_le` holds at the shipped rate and for the price of a stored
    reference of one unit. -/
theorem step_at_premise_witness : (200 : Nat) < 2 ^ 55 ∧ (2 ^ 32 : Nat) ≤ P_MAX_Q32 := by
  decide

/-- Negative control: a price of `2 * P_MAX_Q32` is outside the bound kept by the codec. -/
theorem bound_negative_control : ¬ (2 * P_MAX_Q32 ≤ P_MAX_Q32) := by
  decide

end Interface.SecureReferenceBound
