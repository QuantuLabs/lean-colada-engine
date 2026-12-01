/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CrossM

/-!
# Hand specification of what the two account encoders check

Hand specification of what the two account encoders check, as the eight cross collateral moves
of `cross.rs` see it (program candidate d8a4d29f): `CrossBucketVNext::encode`
(state/cross.rs:69) and `CrossAllocationVNext::encode` (state/cross.rs:129) refuse an account
that fails their check with `InvalidAccountData`. The checks on the fields the moves never write
(the bucket's decimals, mint shape and keys; the allocation's keys) are read in
`Interface/CrossMEnc.lean`; the allocation's status rule reads the fields the moves write and is
stated here. Integers, no extracted code.

A hand-written model: `Interface.CrossMEnc` states the equality of the extracted functions with it.
-/

@[expose] public section
namespace Spec.CrossMEnc
open Spec.CrossM

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The status rule of `CrossAllocationVNext::encode` (state/cross.rs:137-155): a `Ready` or a
    `Swept` allocation holds nothing funded, required or returnable; an `Active` one a basis and
    a margin other than 0 and nothing returnable; a `Reserved` one the same with the margin at
    most the basis; a `PendingReturn` one a basis other than 0. -/
def statusOk (a : Alloc) : Bool :=
  match a.status with
  | .ready => a.funded == 0 && a.required == 0 && a.returnable == 0
  | .active => a.funded != 0 && a.required != 0 && a.returnable == 0
  | .pendingReturn => a.funded != 0
  | .swept => a.funded == 0 && a.required == 0 && a.returnable == 0
  | .reserved =>
    a.funded != 0 && a.required != 0 && decide (a.required ≤ a.funded) && a.returnable == 0

end Spec.CrossMEnc
