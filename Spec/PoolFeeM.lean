/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.PoolM

/-!
# Specification of the LP fee checkpoint of `accounting/pool.rs` (module copy)

Module copy of the hand specification `Spec/PoolFee.lean`
(the LP fee checkpoint, `accounting/pool.rs`),
for the Lean `module` proofs: the same declarations word for word, in the namespace
`RealSpec.PoolFeeM`.

A hand-written model: `Interface.Pool` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.PoolFeeM
open RealSpec.PoolM

/-- `pending_pool_lp_position_fee_claim` (accounting/pool.rs:92): the fee claim accrued since the
    position's checkpoint (`feeClaimDelta` of the accumulator growth), added to the pending
    claim; refused when the accumulator is below the checkpoint (`Underflow`) or the sum leaves
    `u64` (`Overflow`). -/
def pendingClaim (shares pending checkpoint acc : Nat) : Except PoolError Nat :=
  if acc < checkpoint then .error .underflow
  else match feeClaimDelta shares (acc - checkpoint) with
    | .error e => .error e
    | .ok d => if 2 ^ 64 ≤ pending + d then .error .overflow else .ok (pending + d)

/-- `checkpoint_pool_lp_position_fees` (accounting/pool.rs:107): the result, then the new
    checkpoint and pending claim. On success the checkpoint becomes the accumulator and the
    pending claim the new total; on refusal both are unchanged. -/
def checkpointFees (shares pending checkpoint acc : Nat) : Except PoolError Nat × Nat × Nat :=
  match pendingClaim shares pending checkpoint acc with
  | .error e => (.error e, checkpoint, pending)
  | .ok v => (.ok v, acc, v)

set_option linter.deprecated false in
/-- A second checkpoint at the same accumulator credits nothing more. -/
theorem checkpoint_twice {sh p c a v : Nat} (h : pendingClaim sh p c a = .ok v) :
    pendingClaim sh v a a = .ok v := by
  have hv : v < 2 ^ 64 := by
    unfold pendingClaim at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; omega
  unfold pendingClaim feeClaimDelta
  simp only [Nat.lt_irrefl, if_false, Nat.sub_self, Nat.mul_zero, Nat.zero_div]
  show (if 2 ^ 64 ≤ v + 0 then Except.error PoolError.overflow else Except.ok (v + 0)) = Except.ok v
  rw [if_neg (by omega), Nat.add_zero]

end RealSpec.PoolFeeM
