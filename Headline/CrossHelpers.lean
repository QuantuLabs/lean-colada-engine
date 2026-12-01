/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.CrossHelpers

/-!
# Headline theorems on the five status checks of `CrossAllocationVNext`

From `Interface.CrossHelpers`: the helpers `ready_invalid`, `active_invalid`, `reserved_invalid`,
`pending_return_invalid` and `swept_invalid` (`programs/engine/src/state/cross.rs:193-232`,
program commit 5b65de6c) return on every record, and all five answer `false` exactly when the
record read passes the status rules of `encode`
(`Spec.CrossAllocationCodec.statusRefused` is `false`). A concrete `Active` record passes the five
specifications, and for each specification a concrete record it flags is given.

The statements hold of any model that satisfies `Interface.CrossHelpers.Refines`; this file does
not establish that the extraction does.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CrossHelpers
open Interface.CrossHelpers Spec.CrossHelpers Spec.CrossAllocationCodec

variable {m : Model}

/-- None of the five helpers panics: each returns a boolean on every record. -/
theorem helpers_return (h : Refines m) (x : m.R) :
    (∃ b, m.ready_invalid x = ok b) ∧ (∃ b, m.active_invalid x = ok b) ∧
      (∃ b, m.reserved_invalid x = ok b) ∧ (∃ b, m.pending_return_invalid x = ok b) ∧
      (∃ b, m.swept_invalid x = ok b) :=
  ⟨⟨_, h.ready_invalid x⟩, ⟨_, h.active_invalid x⟩, ⟨_, h.reserved_invalid x⟩,
    ⟨_, h.pending_return_invalid x⟩, ⟨_, h.swept_invalid x⟩⟩

/-- The five helpers all answer `false` on a record exactly when the record read passes the
    status rules, `statusRefused` of it is `false`. -/
theorem helpers_false_iff_not_statusRefused (h : Refines m) (x : m.R) :
    (m.ready_invalid x = ok false ∧ m.active_invalid x = ok false ∧
      m.reserved_invalid x = ok false ∧ m.pending_return_invalid x = ok false ∧
      m.swept_invalid x = ok false) ↔ statusRefused (m.view x) = false := by
  rw [h.ready_invalid, h.active_invalid, h.reserved_invalid, h.pending_return_invalid,
    h.swept_invalid, statusRefused_eq_helpers]
  simp only [Result.ok.injEq, Bool.or_eq_false_iff, and_assoc]

/-! ## A concrete record, and the records each specification flags -/

/-- An `Active` (status 1) record with funded basis 2, required margin 1, no returnable atoms,
    the six 32-byte fields of bytes 1 to 6, and every other field zero. -/
def activeRecord : Record where
  status := 1
  bump := 0
  cross_bucket := List.replicate 32 1
  position := List.replicate 32 2
  cross_subbucket := List.replicate 32 3
  market := List.replicate 32 4
  market_incarnation := 0
  collateral_descriptor := List.replicate 32 5
  descriptor_hash := List.replicate 32 6
  funded_basis_atoms := 2
  required_margin_atoms := 1
  returnable_atoms := 0
  revision := 0

/-- The `Active` record passes the status rules. -/
theorem statusRefused_activeRecord : statusRefused activeRecord = false := by
  decide

/-- `readyInvalid` flags a `Ready` record with a funded basis. -/
theorem readyInvalid_flags_funded : readyInvalid { activeRecord with status := 0 } = true := by
  decide

/-- `activeInvalid` flags an `Active` record with returnable atoms. -/
theorem activeInvalid_flags_returnable :
    activeInvalid { activeRecord with returnable_atoms := 1 } = true := by
  decide

/-- `reservedInvalid` flags a `Reserved` record whose required margin is above its funded
    basis. -/
theorem reservedInvalid_flags_margin_above_funded :
    reservedInvalid { activeRecord with status := 4, required_margin_atoms := 3 } = true := by
  decide

/-- `pendingReturnInvalid` flags a `PendingReturn` record without a funded basis. -/
theorem pendingReturnInvalid_flags_unfunded :
    pendingReturnInvalid { activeRecord with status := 2, funded_basis_atoms := 0 } = true := by
  decide

/-- `sweptInvalid` flags a `Swept` record with a funded basis. -/
theorem sweptInvalid_flags_funded : sweptInvalid { activeRecord with status := 3 } = true := by
  decide

end Headline.CrossHelpers
