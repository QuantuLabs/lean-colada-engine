/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FundingM
public import Spec.Stop

/-!
# `funded_signed_floor` on every input, and the quotients its caller passes

`ColadaEngineM.Funding.fundedSignedFloor` states `funded_signed_floor` (`pnl.rs:8` under
programs/engine/src, program commit 5b65de6c) over unbounded integers; its statement on the
extraction holds for `quotient + 1 < 2^127`. The Rust adds the remainder bit with a checked
`u128` addition, converts to `i128` with `as` (two's complement wrap) and negates with a checked
negation. `fundedSignedFloorTotal` follows these steps for every `u128` quotient: inside the
premise it is `fundedSignedFloor` (`fundedSignedFloorTotal_of_lt`); outside, a positive quotient
from `2^127` on is returned wrapped (`u128::MAX` gives `-1`), and the negative branch stops when
the sum leaves `u128` or equals `2^127`.

The only caller, `funded_net_and_capped` (`pnl.rs:16`), passes two quotients, the price's
`n * |exit - entry| / entry` and the funding's `n * (d >> 64) + ((n * (d as u64)) >> 64)`
(`pnl.rs:37`), with `n ≤ 2^44`; both satisfy the premise `quotient + 1 < 2^127`
(`callers_in_domain`).

Integers only; no extracted code.
-/

@[expose] public section

namespace RealSpec.FundedSignedFloorTotal
open ColadaEngineM.Funding (fundedSignedFloor FUNDED_MAX_ENTRY)

/-- Rust's `x as i128` on a `u128` value: the value below `2^127`, the value minus `2^128` from
    `2^127` on. -/
def asI128 (x : Nat) : Int := if x < 2 ^ 127 then (x : Int) else (x : Int) - 2 ^ 128

/-- `funded_signed_floor` (`pnl.rs:8-14`) on every `u128` quotient, in the order of the Rust:
    off the negative branch, the quotient converted to `i128`; on it, `quotient + remainder`
    stops above `u128::MAX`, the sum is converted to `i128`, and the negation stops on
    `i128::MIN`. -/
def fundedSignedFloorTotal (negative : Bool) (quotient : Nat) (remainder : Bool) :
    Except Stop Int :=
  if negative then
    let s := quotient + (if remainder then 1 else 0)
    if 2 ^ 128 - 1 < s then .error .integerOverflow
    else if asI128 s = -2 ^ 127 then .error .integerOverflow
    else .ok (-(asI128 s))
  else .ok (asI128 quotient)

/-- For `quotient + 1 < 2^127`, `fundedSignedFloorTotal` returns `fundedSignedFloor`. -/
theorem fundedSignedFloorTotal_of_lt {negative : Bool} {quotient : Nat} {remainder : Bool}
    (h : quotient + 1 < 2 ^ 127) :
    fundedSignedFloorTotal negative quotient remainder =
      .ok (fundedSignedFloor negative quotient remainder) := by
  unfold fundedSignedFloorTotal fundedSignedFloor asI128
  have hs : quotient + (if remainder then 1 else 0) < 2 ^ 127 := by split <;> omega
  have hq : quotient < 2 ^ 127 := by omega
  have h1 : ¬ 2 ^ 128 - 1 < quotient + (if remainder then 1 else 0) := by omega
  have h2 : ¬ ((quotient + (if remainder then 1 else 0) : Nat) : Int) = -2 ^ 127 := by omega
  cases negative
  · simp only [Bool.false_eq_true, ↓reduceIte, hq]
  · simp only [↓reduceIte, h1, hs, h2]

/-- The two quotients `funded_net_and_capped` (`pnl.rs:16-45`) passes to `funded_signed_floor`,
    for a size of magnitude at most `FUNDED_MAX_ENTRY`, a nonzero `u64` entry, a `u64` exit and
    two `i128` funding indices: the price's `n * |exit - entry| / entry` and the funding's
    `n * (d / 2^64) + (n * (d % 2^64)) / 2^64` (`d = |current - checkpoint|`) are both inside the
    premise `quotient + 1 < 2^127`. -/
theorem callers_in_domain (size : Int) (entry exit : Nat) (checkpoint current : Int)
    (hn : size.natAbs ≤ FUNDED_MAX_ENTRY) (he : 0 < entry) (hx : exit ≤ 2 ^ 64 - 1)
    (hE : entry ≤ 2 ^ 64 - 1) (hc : -2 ^ 127 ≤ checkpoint ∧ checkpoint < 2 ^ 127)
    (hu : -2 ^ 127 ≤ current ∧ current < 2 ^ 127) :
    size.natAbs * (if entry ≤ exit then exit - entry else entry - exit) / entry + 1 < 2 ^ 127 ∧
    size.natAbs * ((current - checkpoint).natAbs / 2 ^ 64) +
      size.natAbs * ((current - checkpoint).natAbs % 2 ^ 64) / 2 ^ 64 + 1 < 2 ^ 127 := by
  have hn' : size.natAbs ≤ 2 ^ 44 := hn
  have hd : (if entry ≤ exit then exit - entry else entry - exit) ≤ 2 ^ 64 - 1 := by
    split <;> omega
  have hm := Nat.mul_le_mul hn' hd
  have hq := Nat.div_le_self (size.natAbs * (if entry ≤ exit then exit - entry else entry - exit))
    entry
  have hD : (current - checkpoint).natAbs < 2 ^ 128 := by omega
  have h1 : (current - checkpoint).natAbs / 2 ^ 64 ≤ 2 ^ 64 - 1 := by omega
  have h2 : (current - checkpoint).natAbs % 2 ^ 64 ≤ 2 ^ 64 - 1 := by omega
  have h3 := Nat.mul_le_mul hn' h1
  have h4 := Nat.mul_le_mul hn' h2
  have h5 := Nat.div_le_self (size.natAbs * ((current - checkpoint).natAbs % 2 ^ 64)) (2 ^ 64)
  constructor <;> omega

/-- The premise holds at the largest size and price move: `2^44 * (2^64 - 1) / 1`. -/
theorem fundedSignedFloorTotal_premise_witness : 2 ^ 44 * (2 ^ 64 - 1) / 1 + 1 < 2 ^ 127 := by
  decide

/-- Inside the premise: a negative quotient of 5 with a remainder floors to `-6`. -/
theorem fundedSignedFloorTotal_witness : fundedSignedFloorTotal true 5 true = .ok (-6) := by
  rfl

/-- Negative control: the same input does not return `-5`. -/
theorem fundedSignedFloorTotal_witness_not : fundedSignedFloorTotal true 5 true ≠ .ok (-5) := by
  intro h
  rw [fundedSignedFloorTotal_witness] at h
  have h' := Except.ok.inj h
  omega

/-- A positive quotient `u128::MAX` with no remainder, outside the premise
    `quotient + 1 < 2^127`: the `as i128` of `funded_signed_floor` (`pnl.rs:8`) wraps it to `-1`,
    where the unbounded specification gives `2^128 - 1`. -/
theorem fundedSignedFloorTotal_wrap :
    fundedSignedFloorTotal false (2 ^ 128 - 1) false = .ok (-1) ∧
      fundedSignedFloor false (2 ^ 128 - 1) false = 2 ^ 128 - 1 := by
  exact ⟨rfl, by decide⟩

/-- A negative quotient `u128::MAX` with a remainder: `quotient + 1` leaves `u128`. -/
theorem fundedSignedFloorTotal_add_stop :
    fundedSignedFloorTotal true (2 ^ 128 - 1) true = .error .integerOverflow := by
  rfl

/-- A negative sum of `2^127`: its `i128` form is `i128::MIN`, whose negation stops. -/
theorem fundedSignedFloorTotal_neg_stop :
    fundedSignedFloorTotal true (2 ^ 127) false = .error .integerOverflow := by
  rfl

end RealSpec.FundedSignedFloorTotal
