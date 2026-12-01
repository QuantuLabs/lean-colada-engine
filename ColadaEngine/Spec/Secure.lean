/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import ColadaEngine.Spec.Basic

/-!
# Secure reference price, secure fills and the open breaker

The secure reference price, secure fills and the open breaker.
Rust source: colada-engine/src/math.rs:518-633 (commit 5a45cbd).

The 256-bit helpers used by `secure_fill` (`checked_mul_u64`, `div_rem_bounded`,
`div_ceil_bounded`, `try_u64`) are taken at their exact `Nat` meaning: product (error at
2^256), floor/ceil quotient (error only on a zero divisor), narrowing (error at 2^64). That
those helpers compute exactly this is stated in `Interface/U256.lean` and `Interface/U256Ops.lean`;
here every divisor is below 2^64, and every product below 2^192.
-/

namespace ColadaEngine.Secure

/-- `SECURE_RATE_BPS_PER_HOUR` (math.rs:518): the reference follows the price at 2 % per hour. -/
def RATE_BPS_PER_HOUR : Nat := 200
/-- `SECURE_STEP_CAP_BPS` (math.rs:519): at most 1 % per step. -/
def STEP_CAP_BPS : Nat := 100
/-- `SECURE_SLOT_MS` (math.rs:520). -/
def SLOT_MS : Nat := 400
/-- `SECURE_BREAKER_BPS` (math.rs:521): opens refused beyond 5 % from the reference. -/
def BREAKER_BPS : Nat := 500
/-- `SECURE_BREAKER_BOTH_SIDES` (math.rs:522). -/
def BREAKER_BOTH_SIDES : Bool := true
/-- `HOUR_MS` (math.rs:524). -/
def HOUR_MS : Nat := 3600000
/-- `SECURE_P_MAX_Q32` (math.rs:526): the largest `u64` price in Q32. -/
def P_MAX_Q32 : Nat := (2 ^ 64 - 1) * 2 ^ 32

/-- `i64::MIN`, the smallest value of a Rust `i64`. -/
def I64_MIN : Int := -2 ^ 63
/-- `i64::MAX`, the largest value of a Rust `i64`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- `SecureStepMode` (math.rs:529). -/
inductive StepMode where
  | fresh
  | open
  | frozen
  deriving DecidableEq, Repr

/-- `SecureReferenceVNext` (math.rs:536): the reference price in Q32 and the slot and unix
    time it was last moved at. -/
structure Reference where
  lifted : Bool
  refQ32 : Nat
  slot : Nat
  unix : Int
  deriving DecidableEq, Repr

/-- Rust's `Ord::clamp` on `u128`; the Rust panics when `lo > hi`, which never happens for a
    reference at most `P_MAX_Q32` (`stepPanics_never` in `ColadaEngine/Proofs/Secure.lean`). -/
def clampNat (x lo hi : Nat) : Nat :=
  if x < lo then lo else if hi < x then hi else x

/-- math.rs:554 `secure_reference_step_at` (commit 5a45cbd): moves the reference toward the
    oracle price `p` by at most `rate` bps per hour of elapsed time (the smaller of wall-clock and
    slot time) and at most 1 % per step. A frozen step changes nothing. Otherwise, with `delta`
    the allowed movement and `[lo, hi]` the range around the reference: a price inside
    `[lo, hi]` is taken and the slot and unix time advance, `delta = 0` included (the range is
    then the reference alone); outside it, a fresh step with `delta = 0` keeps the old reference
    and its timestamps, and every other step moves to the price clamped into `[lo, hi]`.
    `unix.saturating_sub(r.unix)` is clamped to the `i64` range, then to 0 from below.
    For `r.refQ32 ≤ P_MAX_Q32`, `r.ref_q32 * num` and `r.ref_q32 + delta` are at most
    `u128::MAX` (`referenceStepAt_no_overflow`) and `lo ≤ hi` (`stepPanics_never`; `stepPanics` is
    the condition of the clamp stop). The release function (`secure.rs:41`, program commit
    5b65de6c) returns the reference unchanged whenever `delta = 0`, before the range test, and
    checks the rate product as well: its outcome on every input is
    `RealSpec.SecureStepTotal.stepAtTotal`. -/
def referenceStepAt (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode) :
    Reference :=
  if mode = .frozen then r else
    let du := (max (max I64_MIN (min I64_MAX (unix - r.unix))) 0).toNat * 1000
    let ds := (slot - r.slot) * SLOT_MS
    let num := min (rate * min du ds) (STEP_CAP_BPS * HOUR_MS)
    let delta := r.refQ32 * num / (10000 * HOUR_MS)
    let lo := r.refQ32 - delta
    let hi := min (r.refQ32 + delta) P_MAX_Q32
    let pq := p * 2 ^ 32
    let moveTo := fun (x : Nat) => (⟨r.lifted, x, max r.slot slot, max r.unix unix⟩ : Reference)
    if lo ≤ pq ∧ pq ≤ hi then moveTo pq
    else if delta = 0 ∧ mode = .fresh then r
    else moveTo (clampNat pq lo hi)

/-- math.rs:545 `secure_reference_step`: the step at 2 % per hour. -/
def referenceStep (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode) : Reference :=
  referenceStepAt RATE_BPS_PER_HOUR r p slot unix mode

/-- math.rs:612 `checked_secure_fill`: the fill price for a matcher price `x` quoted at
    oracle price `p`, rescaled to the reference: a buy pays at least the worse of the oracle and
    the reference (rounded up), a sell receives at most the worse of the two (rounded down, at
    least 1). -/
def checkedFill (x p refQ32 : Nat) (buy : Bool) : Except MathError Nat :=
  let pq := p * 2 ^ 32
  let s := if buy then max pq refQ32 else min pq refQ32
  let pd := max p 1
  if U256_MAX < s * x then .error .u256Overflow else
    let prod := s * x
    if buy then
      let q := ceilDiv prod pd
      let xq := if s < q then q else s
      let v := ceilDiv xq (2 ^ 32)
      if U64_MAX < v then .error .invalidNarrowing else .ok v
    else
      let q := prod / pd
      let xq := if q < s then q else s
      let v := xq / 2 ^ 32
      if U64_MAX < v then .error .invalidNarrowing else .ok (max v 1)

/-- math.rs:582 `secure_fill`: `checked_secure_fill` with every failure saturated (a buy to
    `u64::MAX`, a sell to 1 on a product overflow, `u64::MAX` on a narrowing failure). -/
def fill (x p refQ32 : Nat) (buy : Bool) : Nat :=
  let pq := p * 2 ^ 32
  let s := if buy then max pq refQ32 else min pq refQ32
  let pd := max p 1
  if U256_MAX < s * x then (if buy then U64_MAX else 1) else
    let prod := s * x
    if buy then
      let q := ceilDiv prod pd
      let xq := if s < q then q else s
      let v := ceilDiv xq (2 ^ 32)
      if U64_MAX < v then U64_MAX else v
    else
      let q := prod / pd
      let xq := if q < s then q else s
      let v := xq / 2 ^ 32
      max (if U64_MAX < v then U64_MAX else v) 1

/-- math.rs:629 `secure_breaker_allows_open_sides`: an open is allowed when the oracle price
    is within 5 % of the reference, or (one-sided mode only) when it moves away from the
    reference in the trader's disfavour. -/
def breakerAllowsOpenSides (p refQ32 : Nat) (buy bothSides : Bool) : Bool :=
  let pq := p * 2 ^ 32
  let diff := if pq ≤ refQ32 then refQ32 - pq else pq - refQ32
  decide (diff * 10000 ≤ BREAKER_BPS * refQ32) ||
    (!bothSides && !(if buy then decide (pq < refQ32) else decide (refQ32 < pq)))

/-- math.rs:625 `secure_breaker_allows_open`: both sides guarded. -/
def breakerAllowsOpen (p refQ32 : Nat) (buy : Bool) : Bool :=
  breakerAllowsOpenSides p refQ32 buy BREAKER_BOTH_SIDES

end ColadaEngine.Secure
