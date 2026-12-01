/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CrossMEnc

/-!
# The eight cross moves with the checks of their account encoders, on every input

Hand specification of what each cross collateral move of `cross.rs` (programs/engine, program
commit 5b65de6c) returns on every input, the account encoders it calls included:
`candidate_cross_principal` (cross.rs:5), `candidate_cross_fund` (cross.rs:35),
`candidate_cross_reserve_order` (cross.rs:93), `candidate_cross_cancel_order` (cross.rs:146),
`candidate_cross_consume_order` (cross.rs:188), `candidate_cross_decrease` (cross.rs:243),
`candidate_cross_pending_return` (cross.rs:265) and `candidate_cross_sweep` (cross.rs:293).

A move that `Spec.CrossM` lets write encodes its candidates before it returns them: the bucket
with `CrossBucketVNext::encode` (state/cross.rs:69), then the allocation with
`CrossAllocationVNext::encode` (state/cross.rs:129). Each encoder refuses a candidate that fails
its check with `InvalidAccountData`. The bucket's check reads only fields that no move writes
(`okB`); the allocation's check is its six keys, fields that no move writes (`okK`), and the
status rule `Spec.CrossMEnc.statusOk` on the written fields. A refusal of `Spec.CrossM` and an
answer that returns the input as it is (`Step.same`) run no encoder.

Integers, no extracted code. A hand-written specification: the private proofs state the
extracted moves, with the two encoders translated from the program, against it on every input.
The bytes an encoder writes are not stated here.
-/

@[expose] public section
namespace Spec.CrossMWrite
open Spec.CrossM Spec.CrossMEnc

/-- The answer of a move on a bucket once the bucket encoder has run on the candidate it writes:
    a write is refused with `InvalidAccountData` when the bucket fails the encoder's check
    (`okB = false`); a refusal and an answer without a write are kept. -/
def checkB (okB : Bool) : Except Nat (Step Bucket) → Except Nat (Step Bucket)
  | .ok (.write n) => if okB then .ok (.write n) else .error INVALID_ACCOUNT_DATA
  | .ok .same => .ok .same
  | .error c => .error c

/-- The answer of a move on an allocation once the allocation encoder has run on the candidate it
    writes: a write is refused with `InvalidAccountData` unless the allocation's keys pass the
    encoder's check (`okK`) and the written fields pass the status rule. -/
def checkA (okK : Bool) : Except Nat (Step Alloc) → Except Nat (Step Alloc)
  | .ok (.write n) => if okK && statusOk n then .ok (.write n) else .error INVALID_ACCOUNT_DATA
  | .ok .same => .ok .same
  | .error c => .error c

/-- The answer of a move on a bucket and an allocation once both encoders have run, the bucket's
    first: a write is refused with `InvalidAccountData` unless the bucket passes its check, the
    allocation's keys pass theirs and the written allocation passes the status rule. -/
def checkBA (okB okK : Bool) :
    Except Nat (Step (Bucket × Alloc)) → Except Nat (Step (Bucket × Alloc))
  | .ok (.write (nb, na)) =>
    if okB && okK && statusOk na then .ok (.write (nb, na)) else .error INVALID_ACCOUNT_DATA
  | .ok .same => .ok .same
  | .error c => .error c

/-- `candidate_cross_principal b amount s r withdraw` (cross.rs:5) with its bucket encoder. -/
def principal (okB : Bool) (b : Bucket) (amount s r : Nat) (withdraw : Bool) :
    Except Nat (Step Bucket) :=
  checkB okB (Spec.CrossM.principal b amount s r withdraw)

/-- `candidate_cross_fund b a eb ea f q increase` (cross.rs:35) with its two encoders. -/
def fund (okB okK : Bool) (b : Bucket) (a : Alloc) (eb ea f q : Nat) (increase : Bool) :
    Except Nat (Step (Bucket × Alloc)) :=
  checkBA okB okK (Spec.CrossM.fund b a eb ea f q increase)

/-- `candidate_cross_reserve_order b a eb ea f q` (cross.rs:93) with its two encoders. -/
def reserve (okB okK : Bool) (b : Bucket) (a : Alloc) (eb ea f q : Nat) :
    Except Nat (Step (Bucket × Alloc)) :=
  checkBA okB okK (Spec.CrossM.reserve b a eb ea f q)

/-- `candidate_cross_cancel_order b a eb ea` (cross.rs:146) with its two encoders. -/
def cancel (okB okK : Bool) (b : Bucket) (a : Alloc) (eb ea : Nat) :
    Except Nat (Step (Bucket × Alloc)) :=
  checkBA okB okK (Spec.CrossM.cancel b a eb ea)

/-- `candidate_cross_consume_order b a eb ea f q` (cross.rs:188) with its two encoders: the
    bucket is encoded also when the consumed basis is the reserved one and the bucket is kept. -/
def consume (okB okK : Bool) (b : Bucket) (a : Alloc) (eb ea f q : Nat) :
    Except Nat (Step (Bucket × Alloc)) :=
  checkBA okB okK (Spec.CrossM.consume b a eb ea f q)

/-- `candidate_cross_decrease a er q` (cross.rs:243) with its allocation encoder. -/
def decrease (okK : Bool) (a : Alloc) (er q : Nat) : Except Nat (Step Alloc) :=
  checkA okK (Spec.CrossM.decrease a er q)

/-- `candidate_cross_pending_return a er r` (cross.rs:265) with its allocation encoder, which
    runs only on the write of an `Active` allocation. -/
def pendingReturn (okK : Bool) (a : Alloc) (er r : Nat) : Except Nat (Step Alloc) :=
  checkA okK (Spec.CrossM.pendingReturn a er r)

/-- `candidate_cross_sweep b a eb ea` (cross.rs:293) with its two encoders, which run only on the
    write of a `PendingReturn` allocation. -/
def sweep (okB okK : Bool) (b : Bucket) (a : Alloc) (eb ea : Nat) :
    Except Nat (Step (Bucket × Alloc)) :=
  checkBA okB okK (Spec.CrossM.sweep b a eb ea)

end Spec.CrossMWrite
