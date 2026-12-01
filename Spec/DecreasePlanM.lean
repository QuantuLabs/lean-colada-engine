/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.DecreaseM

/-!
# Hand specification of `apply_live_decrease_position_plan`

Hand specification of `apply_live_decrease_position_plan` (accounting/close.rs:505) at the
program candidate d8a4d29f: the remaining allocation of `decrease_remaining_allocated_atoms`
(accounting/close.rs:455), then the decrease of `Spec/DecreaseM.lean` with that allocation. The
check of the candidate's revision against the plan comes after the candidate's encoding; it is
stated in `Interface/DecreasePlan.lean`. Integers, no extracted code. A refusal is the code of
its error.

A hand-written model: `Interface.DecreasePlan` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.DecreasePlanM
open RealSpec.DecreaseM

/-- `ColadaError::StateVersionMismatch`, read through `EngineError::Custom`. -/
def STATE_VERSION_MISMATCH : Nat := 35

/-- `decrease_remaining_allocated_atoms`: refused with `InvalidArgument` when the reduction is 0 or
    at least the absolute size; otherwise the allocation less its share of the reduction,
    `⌊allocated · reduce / |size|⌋`. The `u128` product, the `u64` conversion of the share and
    the subtraction never fail. -/
def remaining (allocated : Nat) (size : Int) (reduce : Nat) : Except Nat Nat :=
  if reduce = 0 ∨ size.natAbs ≤ reduce then .error INVALID_ARGUMENT
  else .ok (allocated - allocated * reduce / size.natAbs)

/-- `apply_live_decrease_position_plan` up to the candidate's encoding, for a position of
    allocation `allocated`: the remaining allocation, then the decrease with it; the answer is the
    decrease's written fields and the remaining allocation. -/
def plan (allocated : Nat) (p : Pos) (reduce : Nat) : Except Nat (Next × Nat) :=
  match remaining allocated p.size reduce with
  | .error c => .error c
  | .ok r =>
    match decrease p reduce with
    | .error c => .error c
    | .ok n => .ok (n, r)

end RealSpec.DecreasePlanM
