/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FreezeM

/-!
# Properties of the wrapper `freezeW`

Properties of the wrapper `freezeW` (`Spec/FreezeM.lean`): a bucket or a position that fails a
test is refused with `OperationSequenceMismatch`, and otherwise the answer is the freeze's; the
tests read as conjunctions.

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.FreezeM` gives it.
-/

@[expose] public section

namespace RealSpec.FreezeM
open RealSpec.FreezeCoreM

/-- A failed test on the bucket or the position is refused with `OperationSequenceMismatch`. -/
theorem freezeW_shape {q : Except Nat Nat} {p : Pos} {i : In} (h : shape p = false) :
    freezeW q p i = .error SEQUENCE := by
  unfold freezeW; rw [if_pos h]

/-- When the bucket and the position pass the tests, the wrapper is the freeze. -/
theorem freezeW_core {q : Except Nat Nat} {p : Pos} {i : In} (h : shape p = true) :
    freezeW q p i = freeze q i := by
  unfold freezeW; rw [if_neg (by rw [h]; decide)]

/-- An initialized position with nothing written, as a conjunction. -/
theorem pristine_iff (p : Pos) : pristine p = true ↔
    p.initialized = true ∧ p.pnlRemainder = 0 ∧ p.lockedFee = 0 ∧ p.lockedMin = 0 ∧
    p.grossCredit = 0 ∧ p.openNonce = 0 ∧ p.finalNonce = 0 ∧ p.terminalNonce = 0 ∧
    p.sessionZero = true ∧ p.laneZero = true ∧ p.laneSequence = 0 ∧ p.laneId = 0 := by
  simp only [pristine, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The tests on the bucket and the position, as a conjunction. -/
theorem shape_iff (p : Pos) : shape p = true ↔
    p.bucketAllocated = 0 ∧ p.bucketOpen = 0 ∧ p.size = 0 ∧ p.entryPrice = 0 ∧
    p.entryNotional = 0 ∧ p.fundingCheckpoint = 0 ∧ p.fundingRemainder = 0 ∧ p.allocated = 0 ∧
    (pristine p = true ∨ p.collectedOrFinalized = true) := by
  simp only [shape, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

end RealSpec.FreezeM
