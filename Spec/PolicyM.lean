/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the market admission rules and of the execution guard (module copy)

Hand-written specification of the market admission rules and of the execution guard,
`programs/engine/src/quote/policy.rs` and `quote/guard.rs` (commit 006d4f53): pure predicates on
the creation parameters, read as natural numbers. Nothing here is extracted.

A hand-written model: `Interface.Policy` and `Interface.Quote` state the equality of the extracted
functions with it.
-/

@[expose] public section

namespace RealSpec.PolicyM

/-- Oracle flag `SINGLE_SOURCE_TEMPORAL_DEPTH` (bit 1, value 2) is set. -/
def tdFlag (flags : Nat) : Bool := decide (flags &&& 2 ≠ 0)

/-- Oracle flag `SINGLE_SOURCE_NATIVE_TWAP` (bit 2, value 4) is set. -/
def twapFlag (flags : Nat) : Bool := decide (flags &&& 4 ≠ 0)

/-- The policy claims a single-source proof (either flag). -/
def singleSourceProof (flags : Nat) : Bool := tdFlag flags || twapFlag flags

/-- Both single-source proof flags. -/
def multipleSingleSourceProofs (flags : Nat) : Bool := tdFlag flags && twapFlag flags

/-- Routeability tier: A (3) or C (1). -/
def validRouteability (v : Nat) : Bool := decide (v = 3) || decide (v = 1)

/-- Risk tier: A (3) or C (1); B (2) and unrated (255) only without a single-source proof. -/
def validRiskTier (v flags : Nat) : Bool :=
  decide (v = 3) || (decide (v = 1) ||
    (!singleSourceProof flags && (decide (v = 2) || decide (v = 255))))

/-- Cap safety factor of each risk tier: A 6, B 8, C 10, unrated 10; any other tier refused. -/
def capSafetyFactorMatches (tier factor : Nat) : Bool :=
  if tier = 3 then decide (factor = 6) else if tier = 2 then decide (factor = 8)
  else if tier = 1 then decide (factor = 10) else if tier = 255 then decide (factor = 10)
  else false

/-- `tier_a` of `is_valid_mimir_policy_tier` (policy.rs:158): route A, risk A, at least one
    source, venue and correlation group. -/
def tierA (route risk src venue corr : Nat) : Bool :=
  decide (route = 3) && (decide (risk = 3) && (decide (0 < src) && (decide (0 < venue) &&
    decide (0 < corr))))

/-- `composite_unrated` (policy.rs:163): no single-source proof, route A, risk unrated (255), at
    least one source, venue and correlation group. -/
def compositeUnrated (flags route risk src venue corr : Nat) : Bool :=
  !singleSourceProof flags && (decide (route = 3) && (decide (risk = 255) &&
    (decide (0 < src) && (decide (0 < venue) && decide (0 < corr)))))

/-- `single_source_tier_c` (policy.rs:169): a single-source proof, route C, risk C, exactly one
    source, venue and correlation group. -/
def singleSourceTierC (flags route risk src venue corr : Nat) : Bool :=
  singleSourceProof flags && (decide (route = 1) && (decide (risk = 1) &&
    (decide (src = 1) && (decide (venue = 1) && decide (corr = 1)))))

/-- `composite_tier_c` (policy.rs:175): no single-source proof, route C, risk C, at least two
    sources, at least one venue and correlation group. -/
def compositeTierC (flags route risk src venue corr : Nat) : Bool :=
  !singleSourceProof flags && (decide (route = 1) && (decide (risk = 1) &&
    (decide (1 < src) && (decide (0 < venue) && decide (0 < corr)))))

/-- `is_valid_mimir_policy_tier` (policy.rs:144): a valid routeability and risk tier, and one of
    four shapes — tier A with at least one source, venue and correlation group; composite
    unrated on route A; single-source tier C with exactly one of each; composite tier C with at
    least two sources (`tierA`, `compositeUnrated`, `singleSourceTierC`, `compositeTierC`, the
    Rust's four cases: `validPolicyTier_eq_cases`). -/
def validPolicyTier (flags route risk src venue corr : Nat) : Bool :=
  validRouteability route && (validRiskTier risk flags &&
  ((decide (route = 3) && (decide (risk = 3) && (decide (0 < src) && (decide (0 < venue) &&
      decide (0 < corr))))) ||
   ((!singleSourceProof flags && (decide (route = 3) && (decide (risk = 255) &&
      (decide (0 < src) && (decide (0 < venue) && decide (0 < corr)))))) ||
   ((singleSourceProof flags && (decide (route = 1) && (decide (risk = 1) &&
      (decide (src = 1) && (decide (venue = 1) && decide (corr = 1)))))) ||
   (!singleSourceProof flags && (decide (route = 1) && (decide (risk = 1) &&
      (decide (1 < src) && (decide (0 < venue) && decide (0 < corr))))))))))

/-- `validPolicyTier` with the Rust's four named cases. -/
theorem validPolicyTier_eq_cases (flags route risk src venue corr : Nat) :
    validPolicyTier flags route risk src venue corr =
      (validRouteability route && (validRiskTier risk flags &&
        (tierA route risk src venue corr || (compositeUnrated flags route risk src venue corr ||
          (singleSourceTierC flags route risk src venue corr ||
            compositeTierC flags route risk src venue corr))))) :=
  rfl

/-- `temporal_depth_policy_shape` (policy.rs:185): without a single-source proof any shape;
    with one, route C, risk C, one source, venue and group, coverage ≥ 9000 bps and dispersion
    ≤ 50 bps. -/
def temporalDepthShape (flags route risk src venue corr coverage dispersion : Nat) : Bool :=
  !singleSourceProof flags ||
    (decide (route = 1) && (decide (risk = 1) && (decide (src = 1) && (decide (venue = 1) &&
      (decide (corr = 1) && (decide (9000 ≤ coverage) && decide (dispersion ≤ 50)))))))

/-- `is_margin_pair_admissible` (policy.rs:236): tier 0 (500/250), or tier 1 (200/100) with an
    enabled oracle, staleness in `(0, 2]` s, confidence in `(0, 100]` bps and template version
    ≥ 1; initial margin at most 10⁴ and above maintenance. -/
def marginPair (im mm : Nat) (oracle : Bool) (staleness : Int) (conf template : Nat) : Bool :=
  let tier1 := decide (1 ≤ template) && (oracle && (decide (0 < staleness) &&
    (decide (staleness ≤ 2) && (decide (0 < conf) && (decide (conf ≤ 100) &&
      (decide (im = 200) && decide (mm = 100)))))))
  if 10000 < im then false
  else if im ≤ mm then false
  else if im = 500 then (if mm = 250 then true else tier1)
  else tier1

/-- The activation-liquidity ceiling of the numeric envelope. -/
def LIQUIDITY_SAFE_MAX : Nat := 8645182914643402

/-- `NUMERIC_ENVELOPE_LIMIT` (policy.rs:4): `2^110`. -/
def NUMERIC_ENVELOPE_LIMIT : Nat := 2 ^ 110
/-- `NUMERIC_ENVELOPE_MAX_MINT_DECIMAL_SCALE` (policy.rs:5): `10⁹`. -/
def NUMERIC_ENVELOPE_MAX_MINT_DECIMAL_SCALE : Nat := 1000000000
/-- `NUMERIC_ENVELOPE_MAX_FUNDING_DRIFT_BPS` (policy.rs:6): 10,010 bps. -/
def NUMERIC_ENVELOPE_MAX_FUNDING_DRIFT_BPS : Nat := 10010

/-- `validate_numeric_envelope` (policy.rs:206): refused (`Overflow`, 2) when the activation
    liquidity is above `LIQUIDITY_SAFE_MAX` (`NUMERIC_ENVELOPE_LIQUIDITY_SAFE_MAX`) or when its
    widest notional, `liq · (10⁴ + default max spread) · 10⁹ · 10 010`, reaches `2^110`
    (`numericEnvelope_eq_named` states it with the Rust names of the three constants). -/
def numericEnvelope (liq spread : Nat) : Except Nat Unit :=
  if LIQUIDITY_SAFE_MAX < liq then .error 2
  else if 2 ^ 110 ≤ liq * (10000 + min (min (2 * spread) (2 ^ 16 - 1)) 5000) * 1000000000 * 10010
  then .error 2
  else .ok ()

/-- `numericEnvelope` with the Rust names of the limit, the decimal scale and the funding drift. -/
theorem numericEnvelope_eq_named (liq spread : Nat) :
    numericEnvelope liq spread =
      if LIQUIDITY_SAFE_MAX < liq then .error 2
      else if NUMERIC_ENVELOPE_LIMIT ≤ liq * (10000 + min (min (2 * spread) (2 ^ 16 - 1)) 5000) *
          NUMERIC_ENVELOPE_MAX_MINT_DECIMAL_SCALE * NUMERIC_ENVELOPE_MAX_FUNDING_DRIFT_BPS
      then .error 2
      else .ok () :=
  rfl

/-- Precedence of an execution guard (guard.rs:45): terminal-freeze 6 > incident-pause 5 >
    halt (3) 4 > recovery (4) 3 > stale-penalty 2 > bootstrap 1 > fresh 0; any other value 7. -/
def guardRank (g : Nat) : Nat :=
  if g = 6 then 6 else if g = 5 then 5 else if g = 3 then 4 else if g = 4 then 3
  else if g = 2 then 2 else if g = 1 then 1 else if g = 0 then 0 else 7

/-- `strictest_execution_guard` (guard.rs:59): the guard of higher rank, the left one on a tie. -/
def strictestGuard (l r : Nat) : Nat := if guardRank r ≤ guardRank l then l else r

/-- The guard of a market status: active, close-only, safety-only → fresh; paused → incident
    pause; settled → terminal freeze; closed and any other status → halt. -/
def statusGuard (s : Nat) : Nat :=
  if s = 2 then 0 else if s = 3 then 0 else if s = 4 then 0 else if s = 5 then 5
  else if s = 6 then 6 else 3

/-- The guard of an oracle status: fresh → fresh, bootstrap → bootstrap, stale → stale penalty,
    halt → halt, recovery → recovery; any other status → halt. -/
def oracleGuard (o : Nat) : Nat :=
  if o = 1 then 0 else if o = 0 then 1 else if o = 2 then 2 else if o = 3 then 3
  else if o = 4 then 4 else 3

/-- `execution_guard_for_status_and_oracle` (guard.rs:23). -/
def executionGuard (s o : Nat) : Nat := strictestGuard (statusGuard s) (oracleGuard o)

end RealSpec.PolicyM
