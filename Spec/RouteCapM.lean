/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.RouteM

/-!
# Specification of `cap_v2_robust_notional` (module copy)

Module copy of `Spec/RouteCap.lean`, for the Lean `module` proofs: the same declarations word
for word, in the namespace `RealSpec.RouteCapM`.

Rust source: `oracle/route.rs` under `programs/engine/src` at commit 8f7606dd, as `Spec.RouteCap`
gives it.

A hand-written model: `Interface.RouteCap` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.RouteCapM

/-- Matcher error code of `InvalidOraclePrice`. -/
def INVALID_ORACLE_PRICE : Nat := 8

/-- Matcher error code of `Overflow`. -/
def OVERFLOW : Nat := 2

/-- `cap_v2_robust_notional` (route.rs:11): refused (`InvalidOraclePrice`) for a zero
    attacker-loss floor, deviation or safety factor; `Overflow` when `floor · 10⁴` does not fit
    in `u128`; else `⌊⌊floor · 10⁴ / deviation⌋ / safety⌋`. -/
def capV2 (floor deviation safety : Nat) : Except Nat Nat :=
  if floor = 0 ∨ deviation = 0 ∨ safety = 0 then .error INVALID_ORACLE_PRICE
  else if 2 ^ 128 ≤ floor * 10000 then .error OVERFLOW
  else .ok (floor * 10000 / deviation / safety)

/-- The route error of `cap_from_floor` as a matcher code. -/
def routeCode : RealSpec.RouteM.RouteError → Nat
  | .invalid => INVALID_ORACLE_PRICE
  | .overflow => OVERFLOW

set_option linter.deprecated false in
/-- `cap_v2_robust_notional` and `cap_from_floor` return the same cap on every input and refuse
    the same inputs; only the error values differ. -/
theorem capV2_eq_capFromFloor (f d s : Nat) :
    capV2 f d s = (RealSpec.RouteM.capFromFloor f d s).mapError routeCode := by
  unfold capV2 RealSpec.RouteM.capFromFloor
  by_cases h0 : f = 0 ∨ d = 0 ∨ s = 0
  · rw [if_pos h0, if_pos h0]; rfl
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : 2 ^ 128 ≤ f * 10000
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]; rfl

set_option linter.deprecated false in
/-- An accepted cap is at most `floor · 10⁴ / deviation`, and it is the floor's notional
    divided by the product of deviation and safety factor. -/
theorem capV2_ok (f d s c : Nat) (h : capV2 f d s = .ok c) :
    c ≤ f * 10000 / d ∧ c = f * 10000 / (d * s) := by
  unfold capV2 at h
  by_cases h0 : f = 0 ∨ d = 0 ∨ s = 0
  · rw [if_pos h0] at h; cases h
  · by_cases h1 : 2 ^ 128 ≤ f * 10000
    · rw [if_neg h0, if_pos h1] at h; cases h
    · rw [if_neg h0, if_neg h1] at h
      cases h
      exact ⟨Nat.div_le_self _ _, Nat.div_div_eq_div_mul _ _ _⟩

end RealSpec.RouteCapM
