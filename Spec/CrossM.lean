/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the eight cross collateral moves of `cross.rs`

Hand specification of the eight cross collateral moves of `cross.rs` at the program candidate
d8a4d29f: `candidate_cross_principal` (cross.rs:5), `candidate_cross_fund` (cross.rs:35),
`candidate_cross_reserve_order` (cross.rs:93), `candidate_cross_cancel_order` (cross.rs:146),
`candidate_cross_consume_order` (cross.rs:188), `candidate_cross_decrease` (cross.rs:243),
`candidate_cross_pending_return` (cross.rs:265) and `candidate_cross_sweep` (cross.rs:293).
Integers, no extracted code. A bucket and an allocation are read through the fields the moves
read and write. A move answers the code of its refusal, or the fields it writes (the candidate
is then encoded, and an error of the encoder is returned as it is, stated in
`Interface/CrossM.lean`), or that it returns its input as it is.

A hand-written model: `Interface.CrossM` states the equality of the extracted functions with it.
-/

@[expose] public section
namespace Spec.CrossM

/-- `u64::MAX`. -/
def U64_MAX : Nat := 2 ^ 64 - 1
/-- `InvalidInstructionData`. -/
def INVALID_INSTRUCTION_DATA : Nat := 2 ^ 32 + 1
/-- `ColadaError::Overflow`. -/
def OVERFLOW : Nat := 12
/-- `ColadaError::InsufficientBalance`. -/
def INSUFFICIENT_BALANCE : Nat := 22
/-- `ColadaError::StateVersionMismatch`. -/
def STATE_VERSION_MISMATCH : Nat := 35
/-- `ColadaError::OperationSequenceMismatch`. -/
def OPERATION_SEQUENCE_MISMATCH : Nat := 75
/-- `ColadaError::CollateralAllocationMismatch`. -/
def COLLATERAL_ALLOCATION_MISMATCH : Nat := 76
/-- `ColadaError::CollateralConservationViolation`. -/
def COLLATERAL_CONSERVATION_VIOLATION : Nat := 77

/-- The status of a cross allocation, its five variants in declaration order. -/
inductive Status where
  | ready
  | active
  | pendingReturn
  | swept
  | reserved
  deriving DecidableEq

/-- A cross bucket as the moves read it: its free atoms, its deployed basis atoms, its sequence
    and its revision. -/
structure Bucket where
  free : Nat
  deployed : Nat
  sequence : Nat
  revision : Nat
  deriving DecidableEq

/-- A cross allocation as the moves read it: its status, its funded basis atoms, its required
    margin atoms, its returnable atoms and its revision. -/
structure Alloc where
  status : Status
  funded : Nat
  required : Nat
  returnable : Nat
  revision : Nat
  deriving DecidableEq

/-- What a move that does not refuse answers: `write n`, the input with the fields `n` written
    (that candidate is encoded before it is returned); or `same`, the input returned as it is,
    without encoding. -/
inductive Step (α : Type) where
  | write (n : α)
  | same

/-- An allocation that a new funding or a new order may take: `Ready`, or `Swept` with nothing
    funded, required or returnable. -/
abbrev Reusable (a : Alloc) : Prop :=
  a.status = .ready ∨ (a.status = .swept ∧ a.funded = 0 ∧ a.required = 0 ∧ a.returnable = 0)

/-- The allocations a funding accepts: an `Active` one for an increase, a reusable one
    otherwise. -/
abbrev FundAccepts (a : Alloc) (increase : Bool) : Prop :=
  (increase = true ∧ a.status = .active) ∨ (increase = false ∧ Reusable a)

/-- `candidate_cross_principal b amount s r withdraw`: refused with `InvalidInstructionData` for
    an amount of 0, with `StateVersionMismatch` when the expected sequence `s` or revision `r` is
    not the stored one; otherwise the free atoms go down by the amount for a withdrawal (refused
    with `InsufficientBalance` below it) and up by it for a deposit (refused with `Overflow` past
    `u64::MAX`), and the sequence and the revision grow by 1 (refused with `Overflow` past
    `u64::MAX`). -/
def principal (b : Bucket) (amount s r : Nat) (withdraw : Bool) : Except Nat (Step Bucket) :=
  if amount = 0 then .error INVALID_INSTRUCTION_DATA
  else if b.sequence ≠ s ∨ b.revision ≠ r then .error STATE_VERSION_MISMATCH
  else if withdraw = true ∧ b.free < amount then .error INSUFFICIENT_BALANCE
  else if withdraw = false ∧ U64_MAX < b.free + amount then .error OVERFLOW
  else if U64_MAX < b.sequence + 1 ∨ U64_MAX < b.revision + 1 then .error OVERFLOW
  else .ok (.write
    { b with
      free := if withdraw then b.free - amount else b.free + amount
      sequence := b.sequence + 1
      revision := b.revision + 1 })

/-- `candidate_cross_fund b a eb ea f q increase`: refused with `StateVersionMismatch` when an
    expected revision is not the stored one; with `CollateralAllocationMismatch` when the
    allocation is not one the funding accepts (`FundAccepts`), or the basis `f` or the margin `q`
    is 0, or the margin is above the basis; then `f` atoms move from the bucket's free atoms
    (refused with `InsufficientBalance` below `f`) to its deployed basis, and the allocation
    becomes `Active` with `f` and `q` added to its basis and margin for an increase and as its
    basis and margin otherwise, nothing returnable; each revision grows by 1. Every sum past
    `u64::MAX` is refused with `Overflow`. -/
def fund (b : Bucket) (a : Alloc) (eb ea f q : Nat) (increase : Bool) :
    Except Nat (Step (Bucket × Alloc)) :=
  if b.revision ≠ eb ∨ a.revision ≠ ea then .error STATE_VERSION_MISMATCH
  else if ¬ FundAccepts a increase ∨ f = 0 ∨ q = 0 ∨ f < q then
    .error COLLATERAL_ALLOCATION_MISMATCH
  else if b.free < f then .error INSUFFICIENT_BALANCE
  else if U64_MAX < b.deployed + f ∨ U64_MAX < b.revision + 1 ∨
      U64_MAX < (if increase then a.funded else 0) + f ∨
      U64_MAX < (if increase then a.required else 0) + q ∨ U64_MAX < a.revision + 1 then
    .error OVERFLOW
  else .ok (.write
    ({ b with free := b.free - f, deployed := b.deployed + f, revision := b.revision + 1 },
     { status := .active
       funded := (if increase then a.funded else 0) + f
       required := (if increase then a.required else 0) + q
       returnable := 0
       revision := a.revision + 1 }))

/-- `candidate_cross_reserve_order b a eb ea f q`: refused with `StateVersionMismatch` when an
    expected revision is not the stored one; with `CollateralAllocationMismatch` when the
    allocation is not reusable, or the basis `f` or the margin `q` is 0, or the margin is above
    the basis; then `f` atoms move from the bucket's free atoms (refused with
    `InsufficientBalance` below `f`) to its deployed basis, and the allocation becomes
    `Reserved` with basis `f`, margin `q` and nothing returnable; each revision grows by 1. Every
    sum past `u64::MAX` is refused with `Overflow`. -/
def reserve (b : Bucket) (a : Alloc) (eb ea f q : Nat) : Except Nat (Step (Bucket × Alloc)) :=
  if b.revision ≠ eb ∨ a.revision ≠ ea then .error STATE_VERSION_MISMATCH
  else if ¬ Reusable a ∨ f = 0 ∨ q = 0 ∨ f < q then .error COLLATERAL_ALLOCATION_MISMATCH
  else if b.free < f then .error INSUFFICIENT_BALANCE
  else if U64_MAX < b.deployed + f ∨ U64_MAX < b.revision + 1 ∨ U64_MAX < a.revision + 1 then
    .error OVERFLOW
  else .ok (.write
    ({ b with free := b.free - f, deployed := b.deployed + f, revision := b.revision + 1 },
     { status := .reserved, funded := f, required := q, returnable := 0,
       revision := a.revision + 1 }))

/-- `candidate_cross_cancel_order b a eb ea`: refused with `StateVersionMismatch` when an
    expected revision is not the stored one, with `CollateralAllocationMismatch` when the
    allocation is not `Reserved`; then its basis moves from the bucket's deployed basis (refused
    with `CollateralConservationViolation` below it) back to the free atoms (refused with
    `Overflow` past `u64::MAX`), and the allocation becomes `Ready` with nothing funded, required
    or returnable; each revision grows by 1 (refused with `Overflow` past `u64::MAX`). -/
def cancel (b : Bucket) (a : Alloc) (eb ea : Nat) : Except Nat (Step (Bucket × Alloc)) :=
  if b.revision ≠ eb ∨ a.revision ≠ ea then .error STATE_VERSION_MISMATCH
  else if a.status ≠ .reserved then .error COLLATERAL_ALLOCATION_MISMATCH
  else if U64_MAX < b.free + a.funded then .error OVERFLOW
  else if b.deployed < a.funded then .error COLLATERAL_CONSERVATION_VIOLATION
  else if U64_MAX < b.revision + 1 ∨ U64_MAX < a.revision + 1 then .error OVERFLOW
  else .ok (.write
    ({ b with free := b.free + a.funded, deployed := b.deployed - a.funded,
              revision := b.revision + 1 },
     { status := .ready, funded := 0, required := 0, returnable := 0,
       revision := a.revision + 1 }))

/-- The allocation after a consumed order with basis `f` and margin `q`: `Active`, basis `f`,
    margin `q`, its returnable atoms kept and its revision grown by 1. -/
def consumed (a : Alloc) (f q : Nat) : Alloc :=
  { a with status := .active, funded := f, required := q, revision := a.revision + 1 }

/-- `candidate_cross_consume_order b a eb ea f q`: refused with `StateVersionMismatch` when an
    expected revision is not the stored one; with `CollateralAllocationMismatch` when the
    allocation is not `Reserved`, or the basis `f` or the margin `q` is 0, or the margin is above
    the basis, or the bucket's deployed basis is below the reserved basis. When `f` is the
    reserved basis the bucket is kept as it is (its revision too); otherwise the reserved basis
    returns to the free atoms and `f` leaves them (refused with `InsufficientBalance` below `f`),
    the deployed basis moves from the reserved basis to `f`, and the bucket's revision grows by
    1. The allocation becomes `consumed a f q`. Every sum past `u64::MAX` is refused with
    `Overflow`. The code's `CollateralConservationViolation` refusal cannot happen after the
    deployed basis test. -/
def consume (b : Bucket) (a : Alloc) (eb ea f q : Nat) : Except Nat (Step (Bucket × Alloc)) :=
  if b.revision ≠ eb ∨ a.revision ≠ ea then .error STATE_VERSION_MISMATCH
  else if a.status ≠ .reserved ∨ f = 0 ∨ q = 0 ∨ f < q ∨ b.deployed < a.funded then
    .error COLLATERAL_ALLOCATION_MISMATCH
  else if f = a.funded then
    if U64_MAX < a.revision + 1 then .error OVERFLOW
    else .ok (.write (b, consumed a f q))
  else if U64_MAX < b.free + a.funded then .error OVERFLOW
  else if b.free + a.funded < f then .error INSUFFICIENT_BALANCE
  else if U64_MAX < b.deployed - a.funded + f ∨ U64_MAX < b.revision + 1 ∨
      U64_MAX < a.revision + 1 then .error OVERFLOW
  else .ok (.write
    ({ b with free := b.free + a.funded - f, deployed := b.deployed - a.funded + f,
              revision := b.revision + 1 },
     consumed a f q))

/-- `candidate_cross_decrease a er q`: refused with `StateVersionMismatch` when the expected
    revision is not the stored one, with `CollateralAllocationMismatch` when the allocation is
    not `Active`, or the new margin `q` is 0 or above the current one; otherwise the margin
    becomes `q` and the revision grows by 1 (refused with `Overflow` past `u64::MAX`). -/
def decrease (a : Alloc) (er q : Nat) : Except Nat (Step Alloc) :=
  if a.revision ≠ er then .error STATE_VERSION_MISMATCH
  else if a.status ≠ .active ∨ q = 0 ∨ a.required < q then .error COLLATERAL_ALLOCATION_MISMATCH
  else if U64_MAX < a.revision + 1 then .error OVERFLOW
  else .ok (.write { a with required := q, revision := a.revision + 1 })

/-- `candidate_cross_pending_return a er r`: refused with `StateVersionMismatch` when the
    expected revision is not the stored one. An `Active` allocation becomes `PendingReturn` with
    `r` returnable atoms and its revision grown by 1 (refused with `Overflow` past `u64::MAX`); a
    `PendingReturn` allocation that already holds `r` returnable atoms, and a `Swept` allocation
    asked for 0, are returned as they are; anything else is refused with
    `OperationSequenceMismatch`. -/
def pendingReturn (a : Alloc) (er r : Nat) : Except Nat (Step Alloc) :=
  if a.revision ≠ er then .error STATE_VERSION_MISMATCH
  else match a.status with
    | .active =>
      if U64_MAX < a.revision + 1 then .error OVERFLOW
      else .ok (.write
        { a with status := .pendingReturn, returnable := r, revision := a.revision + 1 })
    | .pendingReturn => if a.returnable = r then .ok .same else .error OPERATION_SEQUENCE_MISMATCH
    | .swept => if r = 0 then .ok .same else .error OPERATION_SEQUENCE_MISMATCH
    | .ready => .error OPERATION_SEQUENCE_MISMATCH
    | .reserved => .error OPERATION_SEQUENCE_MISMATCH

/-- `candidate_cross_sweep b a eb ea`: a `Swept` allocation and its bucket are returned as they
    are, before any revision test. Otherwise refused with `StateVersionMismatch` when an expected
    revision is not the stored one, with `OperationSequenceMismatch` when the allocation is not
    `PendingReturn`; then the allocation's basis leaves the bucket's deployed basis (refused with
    `CollateralConservationViolation` below it), its returnable atoms join the free atoms, and
    the allocation becomes `Swept` with nothing funded, required or returnable; each revision
    grows by 1. Every sum past `u64::MAX` is refused with `Overflow`. -/
def sweep (b : Bucket) (a : Alloc) (eb ea : Nat) : Except Nat (Step (Bucket × Alloc)) :=
  if a.status = .swept then .ok .same
  else if b.revision ≠ eb ∨ a.revision ≠ ea then .error STATE_VERSION_MISMATCH
  else if a.status ≠ .pendingReturn then .error OPERATION_SEQUENCE_MISMATCH
  else if b.deployed < a.funded then .error COLLATERAL_CONSERVATION_VIOLATION
  else if U64_MAX < b.free + a.returnable ∨ U64_MAX < b.revision + 1 ∨
      U64_MAX < a.revision + 1 then .error OVERFLOW
  else .ok (.write
    ({ b with deployed := b.deployed - a.funded, free := b.free + a.returnable,
              revision := b.revision + 1 },
     { status := .swept, funded := 0, required := 0, returnable := 0,
       revision := a.revision + 1 }))

end Spec.CrossM
