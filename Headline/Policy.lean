/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Policy

/-!
# Headline theorems on the extracted admission rules and guard order

Headline theorems on the extracted admission rules and guard order, from `Interface.Policy` and
the specification of `Spec/PolicyM.lean`.

Rust source: `quote/policy.rs` and `quote/guard.rs` under `programs/engine/src` at commit 006d4f53,
as `Interface.Policy` gives it.

The theorems take the `Refines` statements of `Interface.Policy` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Policy
open Interface.Policy RealSpec.PolicyM

variable {m : Model}

/-- A market whose oracle flags carry a single-source proof passes the policy tier test either as
    a tier A market on route A with at least one source, venue and correlation group, or as a
    tier C market on route C with exactly one of each. -/
theorem single_source_tier (h : Refines m) {f : Std.U16} {route risk src venue corr : Std.U8}
    (hss : m.has_single_source_proof_flag f = ok true)
    (hx : m.is_valid_mimir_policy_tier f route risk src venue corr = ok true) :
    (route.val = 3 ∧ risk.val = 3 ∧ 0 < src.val ∧ 0 < venue.val ∧ 0 < corr.val) ∨
      (route.val = 1 ∧ risk.val = 1 ∧ src.val = 1 ∧ venue.val = 1 ∧ corr.val = 1) := by
  rw [h.proof_flag] at hss
  rw [h.policy_tier] at hx
  have hs : singleSourceProof f.val = true := (Result.ok_injective hss)
  have hv : validPolicyTier f.val route.val risk.val src.val venue.val corr.val = true :=
    Result.ok_injective hx
  simp only [validPolicyTier, validRouteability, validRiskTier, hs, Bool.not_true,
    Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hv
  omega

/-- With a single-source proof, the temporal-depth rule passes a tier C market on route C with
    one source, venue and correlation group, a coverage of at least 9000 bps and a dispersion of
    at most 50 bps, and no other shape. -/
theorem temporal_depth_single_source (h : Refines m) {f : Std.U16}
    {route risk src venue corr : Std.U8} {cov disp : Std.U16}
    (hss : m.has_single_source_proof_flag f = ok true)
    (hx : m.temporal_depth_policy_shape f route risk src venue corr cov disp = ok true) :
    route.val = 1 ∧ risk.val = 1 ∧ src.val = 1 ∧ venue.val = 1 ∧ corr.val = 1 ∧
      9000 ≤ cov.val ∧ disp.val ≤ 50 := by
  rw [h.proof_flag] at hss
  rw [h.temporal_depth] at hx
  have hs : singleSourceProof f.val = true := (Result.ok_injective hss)
  have hv : temporalDepthShape f.val route.val risk.val src.val venue.val corr.val cov.val
      disp.val = true := Result.ok_injective hx
  simp only [temporalDepthShape, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hv
  omega

/-- The strictest of two guards is one of them, of a precedence at least that of each. -/
theorem strictest_guard (h : Refines m) (l r : Std.U8) :
    ∃ x, m.strictest_execution_guard l r = ok x ∧ (x.val = l.val ∨ x.val = r.val) ∧
      guardRank l.val ≤ guardRank x.val ∧ guardRank r.val ≤ guardRank x.val := by
  obtain ⟨x, hx, hv⟩ := h.strictest l r
  refine ⟨x, hx, ?_⟩
  rw [hv]
  unfold strictestGuard
  split <;> omega

/-- The numeric envelope accepts exactly an activation liquidity of at most
    `LIQUIDITY_SAFE_MAX` whose widest notional, `liquidity · (10000 + min(2 · spread, 5000)) ·
    10^9 · 10010`, is below `2^110`; it refuses the others with the error 2. -/
theorem envelope_iff (h : Refines m) (l : Std.U64) (s : Std.U16) :
    (∃ r, m.validate_numeric_envelope l s = ok r ∧
      (Interface.readR m.code (fun _ => ()) r = .ok () ↔
        (l.val ≤ LIQUIDITY_SAFE_MAX ∧
          l.val * (10000 + min (min (2 * s.val) (2 ^ 16 - 1)) 5000) * 1000000000 * 10010 <
            2 ^ 110))) := by
  obtain ⟨r, hx, hr⟩ := h.envelope l s
  refine ⟨r, hx, ?_⟩
  rw [hr]
  unfold numericEnvelope
  generalize l.val * (10000 + min (min (2 * s.val) (2 ^ 16 - 1)) 5000) * 1000000000 * 10010 = P
  by_cases h1 : LIQUIDITY_SAFE_MAX < l.val
  · rw [if_pos h1]
    exact ⟨fun he => (by cases he), fun ⟨a, _⟩ => absurd h1 (Nat.not_lt.mpr a)⟩
  · rw [if_neg h1]
    by_cases h2 : 2 ^ 110 ≤ P
    · rw [if_pos h2]
      exact ⟨fun he => (by cases he), fun ⟨_, b⟩ => absurd h2 (Nat.not_le.mpr b)⟩
    · rw [if_neg h2]
      exact ⟨fun _ => ⟨Nat.not_lt.mp h1, Nat.not_le.mp h2⟩, fun _ => rfl⟩

end Headline.Policy
