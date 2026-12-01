/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import Spec.Policy
import Mathlib.Tactic.SplitIfs

/-!
# Properties of the hand specification of the admission rules and of the execution guard

Properties of the hand specification of the admission rules and of the execution guard
(`RealSpec.Policy`): the shapes that admit a single-source market, the margin pairs that pass,
when the guard lets a trade through as fresh, and how the strictest guard is chosen. Pure
natural-number facts.

Rust source: `quote/policy.rs` and `quote/guard.rs` under `programs/engine/src` at commit 8f7606dd,
as `Spec.Policy` gives it.
-/

namespace RealSpec.Policy

set_option maxHeartbeats 20000

/-- A policy claiming a single-source proof is admitted only in the tier A shape or as a
    single-source tier C market (one source, one venue, one correlation group). -/
theorem singleSource_admitted_shape {flags route risk src venue corr : Nat}
    (hss : singleSourceProof flags = true)
    (h : validPolicyTier flags route risk src venue corr = true) :
    (route = 3 ∧ risk = 3 ∧ 0 < src ∧ 0 < venue ∧ 0 < corr) ∨
      (route = 1 ∧ risk = 1 ∧ src = 1 ∧ venue = 1 ∧ corr = 1) := by
  simp only [validPolicyTier, validRouteability, validRiskTier, hss, Bool.not_true,
    Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  omega

/-- A single-source proof passes the temporal-depth rule only as a tier C market with one
    source, venue and group, coverage at least 9000 bps and dispersion at most 50 bps. -/
theorem temporalDepth_singleSource {flags route risk src venue corr cov disp : Nat}
    (hss : singleSourceProof flags = true)
    (h : temporalDepthShape flags route risk src venue corr cov disp = true) :
    route = 1 ∧ risk = 1 ∧ src = 1 ∧ venue = 1 ∧ corr = 1 ∧ 9000 ≤ cov ∧ disp ≤ 50 := by
  simp only [temporalDepthShape, hss, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  omega

/-- The margin pairs admitted: 500/250, or 200/100 with an enabled oracle, a staleness bound in
    `(0, 2]` s, a confidence bound in `(0, 100]` bps and a template version at least 1. -/
theorem marginPair_true_iff (im mm : Nat) (oracle : Bool) (st : Int) (conf tmpl : Nat) :
    marginPair im mm oracle st conf tmpl = true ↔
      (im = 500 ∧ mm = 250) ∨
      (im = 200 ∧ mm = 100 ∧ oracle = true ∧ 0 < st ∧ st ≤ 2 ∧ 0 < conf ∧ conf ≤ 100 ∧
        1 ≤ tmpl) := by
  cases oracle <;> unfold marginPair <;> dsimp only <;> split_ifs <;>
    simp only [Bool.false_eq_true, Bool.true_and, Bool.and_false, Bool.false_and,
      Bool.and_eq_true, decide_eq_true_eq, true_and, false_and, and_false, or_false,
      true_iff, false_iff, not_and, not_or] <;> omega

theorem guardRank_eq_zero (g : Nat) : guardRank g = 0 ↔ g = 0 := by
  unfold guardRank; split_ifs <;> simp_all

/-- The strictest of two guards is one of them, of rank at least the rank of each. -/
theorem strictest_rank_ge (l r : Nat) :
    guardRank l ≤ guardRank (strictestGuard l r) ∧ guardRank r ≤ guardRank (strictestGuard l r) := by
  unfold strictestGuard; split <;> omega

theorem strictest_mem (l r : Nat) : strictestGuard l r = l ∨ strictestGuard l r = r := by
  unfold strictestGuard; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem strictest_eq_zero (l r : Nat) : strictestGuard l r = 0 ↔ l = 0 ∧ r = 0 := by
  have hl1 := (guardRank_eq_zero l).1; have hl2 := (guardRank_eq_zero l).2
  have hr1 := (guardRank_eq_zero r).1; have hr2 := (guardRank_eq_zero r).2
  unfold strictestGuard; split <;> constructor <;> intro <;> omega

theorem statusGuard_eq_zero (s : Nat) : statusGuard s = 0 ↔ s = 2 ∨ s = 3 ∨ s = 4 := by
  unfold statusGuard; split_ifs <;> simp_all

theorem oracleGuard_eq_zero (o : Nat) : oracleGuard o = 0 ↔ o = 1 := by
  unfold oracleGuard; split_ifs <;> simp_all

/-- The guard is fresh (0) exactly for an active, close-only or safety-only market (status 2, 3
    or 4) with a fresh oracle (status 1). -/
theorem executionGuard_fresh_iff (s o : Nat) :
    executionGuard s o = 0 ↔ (s = 2 ∨ s = 3 ∨ s = 4) ∧ o = 1 := by
  unfold executionGuard
  rw [strictest_eq_zero, statusGuard_eq_zero, oracleGuard_eq_zero]

/-- A market status outside `2..7` maps to the bootstrap guard (1). -/
theorem statusGuard_unknown (s : Nat) (h : 7 < s ∨ s < 2) : statusGuard s = 1 := by
  unfold statusGuard; split_ifs <;> simp_all <;> omega

/-- An oracle status outside `0..4` maps to the halt guard (3). -/
theorem oracleGuard_unknown (o : Nat) (h : 4 < o) : oracleGuard o = 3 := by
  unfold oracleGuard; split_ifs <;> simp_all <;> omega

end RealSpec.Policy
