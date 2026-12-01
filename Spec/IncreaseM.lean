/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.DecreaseM

/-!
# Hand specification of `candidate_increase_position`

Hand specification of `candidate_increase_position` (accounting/position.rs:263) at the program
candidate d8a4d29f, on the shape check of `Spec/PositionShape.lean`, which it runs before its own
tests.
Integers, no extracted code; the position is read through the fields the function reads, and
the increase returns the fields it writes. The two `U256` operations the function calls are read
through their exact results: the product, and the quotient rounded up for a long and down for a
short (stated for the extracted operations in `Interface/U256Ops.lean`). A refusal is the code of
its error.

A hand-written model: `Interface.Increase` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.IncreaseM
open RealSpec.PositionShape
open RealSpec.DecreaseM (INVALID_ARGUMENT I128_MAX inI128)

/-- `InvalidOraclePrice`. -/
def INVALID_PRICE : Nat := 29
/-- `i64::MAX`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- A value of `i64`. -/
def inI64 (x : Int) : Bool := decide (I64_MIN ≤ x ∧ x ≤ I64_MAX)

/-- A value of `u64`. -/
def inU64 (x : Int) : Bool := decide (0 ≤ x ∧ x ≤ U64_MAX)

/-- The side of a signed size: `true` above 0. -/
def side (x : Int) : Bool := decide (0 < x)

/-- A position as the increase reads it: the fields of the shape check, the revision and the
    allocated atoms. -/
structure Pos extends RealSpec.PositionShape.Pos where
  revision : Nat
  allocated : Nat

/-- The fields the increase writes: the signed size, the entry price, the entry notional, the
    funding checkpoint and remainder, the allocated atoms and the revision. -/
structure Next where
  size : Int
  entryPrice : Nat
  notional : Nat
  fundingCheckpoint : Int
  fundingRemainder : Int
  allocated : Nat
  revision : Nat

/-- The quotient of `num` by `den`, rounded up when `up` holds and down otherwise. -/
def entryAfter (up : Bool) (num den : Nat) : Nat :=
  if up then (num + den - 1) / den else num / den

/-- `candidate_increase_position` on a position `p`, a signed size `delta` (quote e6) at the
    execution price `price`, the cumulative funding index `index` and the added atoms `added`:
    the shape check, then a refusal with `InvalidArgument` for a `delta` of 0 or `i64::MIN`, a
    price of 0, or a `delta` on the other side of the size. The size becomes `size + delta`; the
    funding basis `size · checkpoint + delta · index + remainder` is split by Euclidean division
    by the new size into a checkpoint and a remainder. The entry price becomes
    `|next| · entry · price` over `|size| · price + |delta| · entry`, rounded up for a long and down
    for a short, refused with `InvalidOraclePrice` when it is 0. The allocated atoms grow by
    `added` and the revision by 1. Refused with `Overflow` when a sum or product leaves its Rust
    type (`i64`, `i128`, `u128`, `U256`), at `i128::MIN / -1`, for a remainder outside `u64`, for a
    zero denominator and for an entry price from `2^64` on. The position is then encoded, and an
    error of the encoder is returned as it is (stated in `Interface/Increase.lean`). -/
def increase (p : Pos) (delta : Int) (price : Nat) (index : Int) (added : Nat) : Except Nat Next :=
  match shape p.toPos with
  | .error c => .error c
  | .ok () =>
    if delta = 0 ∨ delta = I64_MIN ∨ price = 0 ∨ side p.size ≠ side delta then
      .error INVALID_ARGUMENT
    else if !inI64 (p.size + delta) then .error OVERFLOW
    else if !inI128 (p.size * p.fundingCheckpoint) then .error OVERFLOW
    else if !inI128 (delta * index) then .error OVERFLOW
    else if !inI128 (p.size * p.fundingCheckpoint + delta * index) then .error OVERFLOW
    else if !inI128 (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) then
      .error OVERFLOW
    else if p.size + delta = 0 ∨
        (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder = I128_MIN ∧
          p.size + delta = -1) then .error OVERFLOW
    else if !inU64 (Int.emod (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder)
        (p.size + delta)) then .error OVERFLOW
    else if 2 ^ 128 ≤ (p.size + delta).natAbs * p.entryPrice then .error OVERFLOW
    else if 2 ^ 256 ≤ (p.size + delta).natAbs * p.entryPrice * price then .error OVERFLOW
    else if 2 ^ 128 ≤ p.size.natAbs * price then .error OVERFLOW
    else if 2 ^ 128 ≤ delta.natAbs * p.entryPrice then .error OVERFLOW
    else if 2 ^ 128 ≤ p.size.natAbs * price + delta.natAbs * p.entryPrice then .error OVERFLOW
    else if p.size.natAbs * price + delta.natAbs * p.entryPrice = 0 then .error OVERFLOW
    else if 2 ^ 64 ≤ entryAfter (side delta) ((p.size + delta).natAbs * p.entryPrice * price)
        (p.size.natAbs * price + delta.natAbs * p.entryPrice) then .error OVERFLOW
    else if entryAfter (side delta) ((p.size + delta).natAbs * p.entryPrice * price)
        (p.size.natAbs * price + delta.natAbs * p.entryPrice) = 0 then .error INVALID_PRICE
    else if 2 ^ 64 ≤ p.allocated + added then .error OVERFLOW
    else if 2 ^ 64 ≤ p.revision + 1 then .error OVERFLOW
    else .ok ⟨p.size + delta,
      entryAfter (side delta) ((p.size + delta).natAbs * p.entryPrice * price)
        (p.size.natAbs * price + delta.natAbs * p.entryPrice),
      (p.size + delta).natAbs,
      Int.ediv (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) (p.size + delta),
      Int.emod (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) (p.size + delta),
      p.allocated + added, p.revision + 1⟩

end RealSpec.IncreaseM
