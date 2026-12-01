/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.PositionShape

/-!
# Hand specification of `candidate_decrease_position`

Hand specification of `candidate_decrease_position` (accounting/position.rs:346) at the program
candidate d8a4d29f, on the shape check of `Spec/PositionShape.lean`, which it runs before its own
tests.
Integers, no extracted code; the position is read through the fields the function reads, and
the decrease returns the fields it writes. A refusal is the code of its error.

A hand-written model: `Interface.Decrease` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.DecreaseM
open RealSpec.PositionShape

/-- `InvalidArgument`. -/
def INVALID_ARGUMENT : Nat := 2 ^ 32
/-- `i128::MAX`. -/
def I128_MAX : Int := 2 ^ 127 - 1

/-- A position as the decrease reads it: the fields of the shape check and the revision. -/
structure Pos extends RealSpec.PositionShape.Pos where
  revision : Nat

/-- The fields the decrease writes besides the allocation: the signed size, the entry notional,
    the funding checkpoint and remainder, and the revision. -/
structure Next where
  size : Int
  notional : Nat
  fundingCheckpoint : Int
  fundingRemainder : Int
  revision : Nat

/-- A value of `i128`. -/
def inI128 (x : Int) : Bool := decide (I128_MIN ≤ x ∧ x ≤ I128_MAX)

/-- The size after a reduction `reduce`: `reduce` closer to 0. -/
def nextSize (size : Int) (reduce : Nat) : Int := size - size.sign * reduce

/-- The funding basis at the size `next`: `next · checkpoint + remainder`. -/
def basis (next checkpoint remainder : Int) : Int := next * checkpoint + remainder

/-- `candidate_decrease_position` on a position `p` and a reduction `reduce` (quote e6): the shape
    check, then a refusal with `InvalidArgument` for a reduction of 0 or of at least the absolute
    size; otherwise the size moves `reduce` toward 0, and the funding basis taken at the new size
    is split again by Euclidean division by the new size into a checkpoint and a remainder, and
    the revision grows by 1. Refused with `Overflow` when the product of the new size and the
    checkpoint or the basis leaves `i128`, at `i128::MIN / -1`, and when the revision is `u64::MAX`.
    The position is then encoded, and an error of the encoder is returned as it is (stated in
    `Interface/Decrease.lean`). -/
def decrease (p : Pos) (reduce : Nat) : Except Nat Next :=
  match shape p.toPos with
  | .error c => .error c
  | .ok () =>
    if reduce = 0 ∨ p.size.natAbs ≤ reduce then .error INVALID_ARGUMENT
    else
      let next := nextSize p.size reduce
      if !inI128 (next * p.fundingCheckpoint) then .error OVERFLOW
      else if !inI128 (basis next p.fundingCheckpoint p.fundingRemainder) then .error OVERFLOW
      else if basis next p.fundingCheckpoint p.fundingRemainder = I128_MIN ∧ next = -1 then
        .error OVERFLOW
      else if 2 ^ 64 ≤ p.revision + 1 then .error OVERFLOW
      else .ok ⟨next, next.natAbs,
        Int.ediv (basis next p.fundingCheckpoint p.fundingRemainder) next,
        Int.emod (basis next p.fundingCheckpoint p.fundingRemainder) next, p.revision + 1⟩

end RealSpec.DecreaseM
