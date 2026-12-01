/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SecureStep

/-!
# Headline theorems on the secure reference step and the open breaker at 006d4f53

Headline theorems on the secure reference step and the open breaker at the program candidate
006d4f53, from `Interface.SecureStep` and the properties of `Spec/SecureCandidateM.lean`.

Rust source: `secure.rs` under `programs/engine/src` at commit 006d4f53, as `Interface.SecureStep`
gives it.

The theorems take the `Refines` statements of `Interface.SecureStep` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SecureStep
open Interface.SecureStep
open RealSpec.SecureCandidateM (StepOk P_MAX_Q32 candidateStepAt_props candidateStepAt_frozen
  RATE_BPS_PER_HOUR)

variable {m : Model}

theorem u64_le (x : Std.U64) : x.val ≤ 2 ^ 64 - 1 := by
  have h := x.hBounds; simp [UScalarTy.numBits] at h; omega

/-- One reference step, at every rate below `2^55`, in every mode, for every `u64` price and slot
    and every `i64` unix time, from a reference whose price is at most `P_MAX_Q32`: it returns a
    reference whose price is within 1 % of the old one, between the old one and the oracle price
    (`p · 2^32`) and at most `P_MAX_Q32`, whose slot and unix time are not below the old ones, and
    whose `lifted` flag is the old one. -/
theorem step_at_bounds (h : Refines m) (rate : Std.U128) (r : m.Ref) (p slot : Std.U64)
    (unix : Std.I64) (mode : m.Mode) (hrate : rate.val < 2 ^ 55)
    (hr : (m.ref_q32 r).val ≤ P_MAX_Q32) :
    ∃ r', m.step_at rate r p slot unix mode = ok r' ∧
      StepOk (m.ref_q32 r).val (p.val * 2 ^ 32) (m.ref_q32 r').val ∧
      (m.slot r).val ≤ (m.slot r').val ∧ (m.unix r).val ≤ (m.unix r').val ∧
      m.lifted r' = m.lifted r := by
  obtain ⟨r', hs, he⟩ := h.step_at rate r p slot unix mode hrate hr
  have hp := candidateStepAt_props rate.val (m.ref r) p.val slot.val unix.val (m.mode mode) hr
    (u64_le p)
  rw [← he] at hp
  exact ⟨r', hs, hp⟩

/-- The same for `secure_reference_step`, the step at 2 % per hour. -/
theorem step_bounds (h : Refines m) (r : m.Ref) (p slot : Std.U64) (unix : Std.I64)
    (mode : m.Mode) (hr : (m.ref_q32 r).val ≤ P_MAX_Q32) :
    ∃ r', m.step r p slot unix mode = ok r' ∧
      StepOk (m.ref_q32 r).val (p.val * 2 ^ 32) (m.ref_q32 r').val ∧
      (m.slot r).val ≤ (m.slot r').val ∧ (m.unix r).val ≤ (m.unix r').val ∧
      m.lifted r' = m.lifted r := by
  obtain ⟨r', hs, he⟩ := h.step r p slot unix mode hr
  have hp := candidateStepAt_props RATE_BPS_PER_HOUR (m.ref r) p.val slot.val unix.val
    (m.mode mode) hr (u64_le p)
  rw [show RealSpec.SecureCandidateM.candidateStepAt RATE_BPS_PER_HOUR (m.ref r) p.val slot.val
    unix.val (m.mode mode) = RealSpec.SecureCandidateM.candidateStep (m.ref r) p.val slot.val
    unix.val (m.mode mode) from rfl, ← he] at hp
  exact ⟨r', hs, hp⟩

/-- In the frozen mode, the step returns a reference with the same four fields. -/
theorem step_at_frozen (h : Refines m) (rate : Std.U128) (r : m.Ref) (p slot : Std.U64)
    (unix : Std.I64) (mode : m.Mode) (hf : m.mode mode = .frozen) (hrate : rate.val < 2 ^ 55)
    (hr : (m.ref_q32 r).val ≤ P_MAX_Q32) :
    ∃ r', m.step_at rate r p slot unix mode = ok r' ∧ m.ref r' = m.ref r := by
  obtain ⟨r', hs, he⟩ := h.step_at rate r p slot unix mode hrate hr
  rw [hf, candidateStepAt_frozen] at he
  exact ⟨r', hs, he⟩

/-- `secure_breaker_allows_open`, for every `u64` price, side and reference price below `2^114`:
    it allows the open exactly when the oracle price `p · 2^32` is within 5 % of the reference. -/
theorem breaker_iff (h : Refines m) (p : Std.U64) (ref : Std.U128) (buy : Bool)
    (hr : ref.val < 2 ^ 114) :
    ∃ b, m.breaker p ref buy = ok b ∧
      (b = true ↔ (if p.val * 2 ^ 32 ≤ ref.val then ref.val - p.val * 2 ^ 32
        else p.val * 2 ^ 32 - ref.val) * 10000 ≤ 500 * ref.val) := by
  refine ⟨_, h.breaker p ref buy hr, ?_⟩
  simp [RealSpec.SecureCandidateM.breakerAllowsOpen,
    RealSpec.SecureCandidateM.breakerAllowsOpenSides, RealSpec.SecureCandidateM.BREAKER_BOTH_SIDES,
    RealSpec.SecureCandidateM.BREAKER_BPS]

end Headline.SecureStep
