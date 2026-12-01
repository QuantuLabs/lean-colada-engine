/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of functions of `oracle::route` (module copy)

Module copy of `Spec/Route.lean`, for the Lean `module` proofs: the same declarations word for
word, in the namespace `RealSpec.RouteM`.

Rust source: `oracle/route.rs` under `programs/engine/src` at commit 8f7606dd, as `Spec.Route` gives
it.

A hand-written model: `Interface.Route` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.RouteM

/-- The two errors of these functions: `InvalidAccountData` and `ArithmeticOverflow`. -/
inductive RouteError where
  | invalid
  | overflow
  deriving DecidableEq, Repr

/-- `cap_from_floor` (route.rs:162): refused (`InvalidAccountData`) for a zero floor, deviation
    or safety factor; `ArithmeticOverflow` when `floor · 10⁴` does not fit in `u128`; else
    `⌊⌊floor · 10⁴ / deviation⌋ / safety⌋`. -/
def capFromFloor (floor deviation safety : Nat) : Except RouteError Nat :=
  if floor = 0 ∨ deviation = 0 ∨ safety = 0 then .error .invalid
  else if 2 ^ 128 ≤ floor * 10000 then .error .overflow
  else .ok (floor * 10000 / deviation / safety)

/-- `requested_collateral_scalar` (route.rs:174): the larger of the two scalars, or the first
    when there is no second. -/
def requestedCollateralScalar (first : Nat) (second : Option Nat) : Nat :=
  match second with
  | none => first
  | some v => max first v

/-- `observation_span_within_limit` (route.rs:216): the two slots are at most 2 apart. -/
def observationSpanWithinLimit (a b : Nat) : Bool := decide (a ≤ b + 2 ∧ b ≤ a + 2)

/-- `FLAG_SAMPLED_PRIMARY` (route.rs:7): bit 3 of the oracle flags. -/
def FLAG_SAMPLED_PRIMARY : Nat := 2 ^ 3
/-- `FLAG_POINT_PRIMARY` (route.rs:8): bit 4 of the oracle flags. -/
def FLAG_POINT_PRIMARY : Nat := 2 ^ 4
/-- `DUAL_PRIMARY` (caps.rs:25): bit 9 of the oracle flags. -/
def DUAL_PRIMARY : Nat := 2 ^ 9

/-- The three flags together are the mask `536`. -/
theorem primary_mask : FLAG_SAMPLED_PRIMARY ||| FLAG_POINT_PRIMARY ||| DUAL_PRIMARY = 536 := by
  decide

/-- `route_cap_clamp` (route.rs:254): the oracle flags carry the sampled-primary (bit 3),
    point-primary (bit 4) or dual-primary (bit 9) flag (mask `536`), or the converter has a
    floor; `routeCapClamp_eq_named` states it with the three flags. -/
def routeCapClamp (flags : Nat) (converterFloor : Bool) : Bool :=
  decide (flags &&& 536 ≠ 0) || converterFloor

/-- `routeCapClamp` with the mask written as the union of the three Rust flags. -/
theorem routeCapClamp_eq_named (flags : Nat) (converterFloor : Bool) :
    routeCapClamp flags converterFloor =
      (decide (flags &&& (FLAG_SAMPLED_PRIMARY ||| FLAG_POINT_PRIMARY ||| DUAL_PRIMARY) ≠ 0) ||
        converterFloor) := by
  rw [primary_mask]; rfl

/-- The final check of `normalize_price`: the mantissa is non-zero and fits in `u64`
    (`InvalidAccountData` otherwise). -/
def mantissaCheck (m : Nat) : Except RouteError Nat :=
  if 2 ^ 64 ≤ m then .error .invalid else if m = 0 then .error .invalid else .ok m

/-- The end of `normalize_price` once the decimal scale is known: for `e < 0`,
    `⌊p · scale / 2⁶⁴⌋` (`ArithmeticOverflow` when `p · scale` does not fit in `u128`); for
    `e > 0`, `⌊p / (2⁶⁴ · scale)⌋` (`ArithmeticOverflow` when `2⁶⁴ · scale` does not fit); for
    `e = 0`, `⌊p / 2⁶⁴⌋`; then `mantissaCheck`. -/
def normalizeWithScale (p : Nat) (e : Int) (scale : Nat) : Except RouteError Nat :=
  if e < 0 then
    if 2 ^ 128 ≤ p * scale then .error .overflow else mantissaCheck (p * scale / 2 ^ 64)
  else if 0 < e then
    if 2 ^ 128 ≤ 2 ^ 64 * scale then .error .overflow else mantissaCheck (p / (2 ^ 64 * scale))
  else mantissaCheck (p / 2 ^ 64)

/-- `normalize_price` (route.rs:124): a Q64.64 point price `p` read with a decimal exponent `e`:
    refused (`InvalidAccountData`) for `p = 0` or `e ∉ [-18, 18]`, else `normalizeWithScale` at
    scale `10^|e|`. -/
def normalizePrice (p : Nat) (e : Int) : Except RouteError Nat :=
  if p = 0 then .error .invalid
  else if e < -18 ∨ 18 < e then .error .invalid
  else normalizeWithScale p e (10 ^ e.natAbs)

end RealSpec.RouteM
