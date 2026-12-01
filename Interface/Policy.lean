/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.PolicyM

/-!
# Interface of the admission rules of `quote/policy.rs` and the guard order of `quote/guard.rs`

Interface of the extracted market admission rules of `quote/policy.rs` and the guard order of
`quote/guard.rs`, programs/engine at the program candidate 006d4f53 (the same extraction at
d8a4d29f): the oracle flag tests, the routeability, risk tier, cap safety, policy tier,
temporal depth and margin pair rules, the guard precedence and the numeric envelope.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Policy
open RealSpec.PolicyM

/-- The extracted functions. -/
structure Model where
  E : Type
  code : E → Nat
  has_single_source_temporal_depth_flag : Std.U16 → Result Bool
  has_single_source_native_twap_flag : Std.U16 → Result Bool
  has_single_source_proof_flag : Std.U16 → Result Bool
  has_multiple_single_source_proof_flags : Std.U16 → Result Bool
  is_valid_mimir_routeability_status : Std.U8 → Std.U16 → Result Bool
  is_valid_mimir_risk_tier : Std.U8 → Std.U16 → Result Bool
  cap_safety_factor_matches_risk_tier : Std.U8 → Std.U16 → Result Bool
  is_valid_mimir_policy_tier : Std.U16 → Std.U8 → Std.U8 → Std.U8 → Std.U8 → Std.U8 → Result Bool
  temporal_depth_policy_shape : Std.U16 → Std.U8 → Std.U8 → Std.U8 → Std.U8 → Std.U8 →
    Std.U16 → Std.U16 → Result Bool
  is_margin_pair_admissible : Std.U16 → Std.U16 → Bool → Std.I64 → Std.U16 → Std.U16 →
    Result Bool
  execution_guard_precedence_rank : Std.U8 → Result Std.U8
  strictest_execution_guard : Std.U8 → Std.U8 → Result Std.U8
  validate_numeric_envelope : Std.U64 → Std.U16 → Result (core.result.Result Unit E)

/-- What each function returns, on every input of the Rust types. None of them fails. -/
structure Refines (m : Model) : Prop where
  temporal_depth_flag : ∀ f, m.has_single_source_temporal_depth_flag f = ok (tdFlag f.val)
  native_twap_flag : ∀ f, m.has_single_source_native_twap_flag f = ok (twapFlag f.val)
  proof_flag : ∀ f, m.has_single_source_proof_flag f = ok (singleSourceProof f.val)
  multiple_proof_flags : ∀ f,
    m.has_multiple_single_source_proof_flags f = ok (multipleSingleSourceProofs f.val)
  routeability : ∀ v f, m.is_valid_mimir_routeability_status v f = ok (validRouteability v.val)
  risk_tier : ∀ v f, m.is_valid_mimir_risk_tier v f = ok (validRiskTier v.val f.val)
  cap_safety : ∀ t c,
    m.cap_safety_factor_matches_risk_tier t c = ok (capSafetyFactorMatches t.val c.val)
  policy_tier : ∀ f route risk src venue corr,
    m.is_valid_mimir_policy_tier f route risk src venue corr =
      ok (validPolicyTier f.val route.val risk.val src.val venue.val corr.val)
  temporal_depth : ∀ f route risk src venue corr cov disp,
    m.temporal_depth_policy_shape f route risk src venue corr cov disp =
      ok (temporalDepthShape f.val route.val risk.val src.val venue.val corr.val cov.val disp.val)
  margin_pair : ∀ im mm oracle stal conf tmpl,
    m.is_margin_pair_admissible im mm oracle stal conf tmpl =
      ok (marginPair im.val mm.val oracle stal.val conf.val tmpl.val)
  rank : ∀ g, ∃ r, m.execution_guard_precedence_rank g = ok r ∧ r.val = guardRank g.val
  strictest : ∀ l r, ∃ x, m.strictest_execution_guard l r = ok x ∧
    x.val = strictestGuard l.val r.val
  /-- `validate_numeric_envelope` (policy.rs:206): `numericEnvelope`; its error 2 is
      `MatcherError::Overflow` read through `EngineError::Custom`. -/
  envelope : ∀ l s, Interface.Refines m.code (m.validate_numeric_envelope l s) (fun _ => ())
    (numericEnvelope l.val s.val)

end Interface.Policy
