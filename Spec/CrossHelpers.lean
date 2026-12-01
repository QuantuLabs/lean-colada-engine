/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.CrossAllocationCodec

/-!
# The five status checks of `CrossAllocationVNext`

Hand specification of the five helpers of `CrossAllocationVNext` that `encode`
(`programs/engine/src/state/cross.rs:129`, program commit 5b65de6c, engine tree 35112c97) calls in
its check: `ready_invalid` (:195), `active_invalid` (:203), `reserved_invalid` (:211),
`pending_return_invalid` (:220) and `swept_invalid` (:226). Each takes the record and answers a
boolean; here each is a function of the record read as a `Spec.CrossAllocationCodec.Record`
(status 0 to 4 is `Ready`, `Active`, `PendingReturn`, `Swept`, `Reserved`). Their disjunction,
in this order, is `Spec.CrossAllocationCodec.statusRefused` (`statusRefused_eq_helpers`).

Plain Lean; nothing here is extracted. This file does not establish that the extracted helpers
answer these values: that is the statement of `Interface.CrossHelpers`.
-/

@[expose] public section

namespace Spec.CrossHelpers
open Spec.CrossAllocationCodec (Record statusRefused)

/-- `ready_invalid` (cross.rs:195): the status is `Ready` and one of the funded basis, required
    margin and returnable atoms is not zero. -/
def readyInvalid (r : Record) : Bool :=
  r.status == 0 && (r.funded_basis_atoms != 0 || r.required_margin_atoms != 0 ||
    r.returnable_atoms != 0)

/-- `active_invalid` (cross.rs:203): the status is `Active` and the funded basis or the required
    margin is zero or the returnable atoms are not. -/
def activeInvalid (r : Record) : Bool :=
  r.status == 1 && (r.funded_basis_atoms == 0 || r.required_margin_atoms == 0 ||
    r.returnable_atoms != 0)

/-- `reserved_invalid` (cross.rs:211): the status is `Reserved` and the funded basis or the
    required margin is zero, the required margin is above the funded basis, or the returnable
    atoms are not zero. -/
def reservedInvalid (r : Record) : Bool :=
  r.status == 4 && (r.funded_basis_atoms == 0 || r.required_margin_atoms == 0 ||
    decide (r.funded_basis_atoms < r.required_margin_atoms) || r.returnable_atoms != 0)

/-- `pending_return_invalid` (cross.rs:220): the status is `PendingReturn` and the funded basis
    is zero. -/
def pendingReturnInvalid (r : Record) : Bool :=
  r.status == 2 && r.funded_basis_atoms == 0

/-- `swept_invalid` (cross.rs:226): the status is `Swept` and one of the funded basis, required
    margin and returnable atoms is not zero. -/
def sweptInvalid (r : Record) : Bool :=
  r.status == 3 && (r.funded_basis_atoms != 0 || r.required_margin_atoms != 0 ||
    r.returnable_atoms != 0)

/-- The amounts the statuses refuse, `Spec.CrossAllocationCodec.statusRefused`, are the
    disjunction of the five helpers' specifications, in the order of the Rust. -/
theorem statusRefused_eq_helpers (r : Record) :
    statusRefused r = (readyInvalid r || activeInvalid r || reservedInvalid r ||
      pendingReturnInvalid r || sweptInvalid r) := rfl

end Spec.CrossHelpers
