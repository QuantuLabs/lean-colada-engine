/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CrossM
public import Spec.CrossMEnc

/-!
# Interface of the eight cross collateral moves with their account encoders

The eight extracted cross collateral moves of `cross.rs` (programs/engine at commit d8a4d29f)
with their two account encoders `CrossBucketVNext::encode` (state/cross.rs:69) and
`CrossAllocationVNext::encode` (state/cross.rs:129) stated: the moves as in
`Interface/CrossM.lean`, and each encoder answering `Ok` exactly when its check passes,
`InvalidAccountData` otherwise, never panicking. The checks on the fields the moves never write
are read on the rest of the account (`bucketOk`, `allocKeysOk`); the allocation's status rule is
`Spec.CrossMEnc.statusOk` on the fields read.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CrossMEnc
open Spec.CrossM Spec.CrossMEnc

/-- The cross model, with the checks of the two encoders on the fields the moves never write:
    `bucketOk`, the bucket's collateral decimals in `6..=9`, its mint shape in `1..=3` and its five
    keys other than 32 zero bytes (state/cross.rs:70-77); `allocKeysOk`, the allocation's six keys
    other than 32 zero bytes (state/cross.rs:131-136). -/
structure Model extends Interface.CrossM.Model where
  bucketOk : KB → Bool
  allocKeysOk : KA → Bool

/-- The moves refine `Interface.CrossM`; the bucket encoder answers `Ok` when `bucketOk` holds on
    the rest of the bucket and `InvalidAccountData` otherwise; the allocation encoder answers `Ok`
    when `allocKeysOk` holds on the rest of the allocation and the status rule on the fields read,
    and `InvalidAccountData` otherwise; neither panics. -/
structure Refines (m : Model) : Prop where
  moves : Interface.CrossM.Refines m.toModel
  encodeB_ok : ∀ b, m.bucketOk (m.keepB b) = true → ∃ v, m.encodeB b = ok (.Ok v)
  encodeB_err : ∀ b, m.bucketOk (m.keepB b) = false →
    ∃ e, m.encodeB b = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA
  encodeA_ok : ∀ a, m.allocKeysOk (m.keepA a) = true → statusOk (m.alloc a) = true →
    ∃ v, m.encodeA a = ok (.Ok v)
  encodeA_err : ∀ a, (m.allocKeysOk (m.keepA a) && statusOk (m.alloc a)) = false →
    ∃ e, m.encodeA a = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA

/-- What a move on the bucket `b` returns when the specification answers `s` and no encoder
    refuses: an error of code `c`; or, for the written fields `n`, the bucket whose fields read are
    `n` and whose other fields are those of `b`; or `b` itself. -/
def Model.DoneB (m : Model) (b : m.B) (x : Result (core.result.Result m.B m.E)) :
    Except Nat (Step Bucket) → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok (.write n) => ∃ c, m.bucket c = n ∧ m.keepB c = m.keepB b ∧ x = ok (.Ok c)
  | .ok .same => x = ok (.Ok b)

/-- The same for a move on the allocation `a`. -/
def Model.DoneA (m : Model) (a : m.A) (x : Result (core.result.Result m.A m.E)) :
    Except Nat (Step Alloc) → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok (.write n) => ∃ c, m.alloc c = n ∧ m.keepA c = m.keepA a ∧ x = ok (.Ok c)
  | .ok .same => x = ok (.Ok a)

/-- The same for a move on the bucket `b` and the allocation `a`. -/
def Model.DoneBA (m : Model) (b : m.B) (a : m.A)
    (x : Result (core.result.Result (m.B × m.A) m.E)) : Except Nat (Step (Bucket × Alloc)) → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok (.write (nb, na)) => ∃ cb ca, m.bucket cb = nb ∧ m.keepB cb = m.keepB b ∧
      m.alloc ca = na ∧ m.keepA ca = m.keepA a ∧ x = ok (.Ok (cb, ca))
  | .ok .same => x = ok (.Ok (b, a))

end Interface.CrossMEnc
