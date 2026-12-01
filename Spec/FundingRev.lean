/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

/-!
# Specification of `execution_funding_revision`

Hand-written specification of `execution_funding_revision`, `programs/engine/src/funding.rs:129`
(commit 8f7606dd): the funding revision an execution records. Natural numbers only.
-/

namespace RealSpec.FundingRev

/-- Errors of `execution_funding_revision`. -/
inductive RevError where
  | stateVersionMismatch
  | arithmeticOverflow

/-- Refused when the last funding slot is zero or later than the slot; the same revision in the
    same slot; the next revision in a later slot (refused when it leaves `u64`). -/
def executionFundingRevision (f0 lastSlot slot : Nat) : Except RevError Nat :=
  if lastSlot = 0 ∨ slot < lastSlot then .error .stateVersionMismatch
  else if slot = lastSlot then .ok f0
  else if 2 ^ 64 ≤ f0 + 1 then .error .arithmeticOverflow
  else .ok (f0 + 1)

end RealSpec.FundingRev
