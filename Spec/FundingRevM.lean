/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of `execution_funding_revision` (module copy)

Module copy of the hand specification `Spec/FundingRev.lean` of `execution_funding_revision`
(`funding.rs:129`), for the Lean `module` proofs: the same declarations word for word, in the
namespace `RealSpec.FundingRevM`.

A hand-written model: `Interface.Funding` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.FundingRevM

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

end RealSpec.FundingRevM
