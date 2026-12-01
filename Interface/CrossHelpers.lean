/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic
public import Spec.CrossHelpers

/-!
# Interface of the five status checks of `CrossAllocationVNext`

The extracted `CrossAllocationVNext::ready_invalid`, `active_invalid`, `reserved_invalid`,
`pending_return_invalid` and `swept_invalid` (`programs/engine/src/state/cross.rs:193-232`,
program commit 5b65de6c, engine tree 35112c97) with their signatures as Aeneas gives them, and the
statement each one answers on every record: its specification of `Spec.CrossHelpers` on the record
read.

The record type is abstract, read through `view` as a `Spec.CrossAllocationCodec.Record`. This
file states; the proofs on the extraction are elsewhere.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CrossHelpers
open Spec.CrossHelpers

/-- The record type `R` of the extraction (`CrossAllocationVNext`), its reading `view`, and the
    five extracted helpers, each taking the record and answering a boolean. -/
structure Model where
  R : Type
  view : R → Spec.CrossAllocationCodec.Record
  ready_invalid : R → Result Bool
  active_invalid : R → Result Bool
  reserved_invalid : R → Result Bool
  pending_return_invalid : R → Result Bool
  swept_invalid : R → Result Bool

/-- On every record, each helper returns (it does not panic) its specification on the record
    read. -/
structure Refines (m : Model) : Prop where
  ready_invalid : ∀ x, m.ready_invalid x = ok (readyInvalid (m.view x))
  active_invalid : ∀ x, m.active_invalid x = ok (activeInvalid (m.view x))
  reserved_invalid : ∀ x, m.reserved_invalid x = ok (reservedInvalid (m.view x))
  pending_return_invalid : ∀ x,
    m.pending_return_invalid x = ok (pendingReturnInvalid (m.view x))
  swept_invalid : ∀ x, m.swept_invalid x = ok (sweptInvalid (m.view x))

end Interface.CrossHelpers
