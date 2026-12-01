/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic

/-!
# Interface of three extracted calls of `cross.rs`

Interface of three extracted calls of `cross.rs`, programs/engine at d8a4d29f:
`candidate_cross_principal` (cross.rs:5), `candidate_cross_decrease` (cross.rs:243) and
`candidate_cross_pending_return` (cross.rs:265). A bucket and an allocation are abstract, read
through the fields each call writes and through the rest of their fields (`keepB`, `keepD`,
`keepP`): a call that keeps that reader writes no other field. What a successful call returns is
stated; the statements hold whatever the account encoders the calls end with return.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CrossCalls

/-- The status of a cross allocation, its five variants in declaration order. -/
inductive Status where
  | Ready
  | Active
  | PendingReturn
  | Swept
  | Reserved
  deriving DecidableEq

/-- The extracted calls, the two account types and their readers. -/
structure Model where
  E : Type
  Bucket : Type
  Alloc : Type
  KB : Type
  KD : Type
  KP : Type
  free : Bucket → Std.U64
  sequence : Bucket → Std.U64
  bucketRev : Bucket → Std.U64
  /-- A bucket's fields other than the free atoms, the sequence and the revision. -/
  keepB : Bucket → KB
  status : Alloc → Status
  required : Alloc → Std.U64
  returnable : Alloc → Std.U64
  allocRev : Alloc → Std.U64
  /-- An allocation's fields other than the required margin and the revision. -/
  keepD : Alloc → KD
  /-- An allocation's fields other than the status, the returnable atoms and the revision. -/
  keepP : Alloc → KP
  principal : Bucket → Std.U64 → Std.U64 → Std.U64 → Bool → Result (core.result.Result Bucket E)
  decrease : Alloc → Std.U64 → Std.U64 → Result (core.result.Result Alloc E)
  pendingReturn : Alloc → Std.U64 → Std.U64 → Result (core.result.Result Alloc E)

/-- When a call succeeds. `principal b amount s r withdraw`: the amount is not zero, the expected
    sequence `s` and revision `r` were the stored ones, the free atoms went down by the amount for
    a withdrawal and up by it for a deposit, the sequence and the revision up by one, and no other
    field changed. `decrease a er q`: the expected revision was the stored one, the new required
    margin `q` is not zero and not above the old one, the revision went up by one, and no other
    field changed. `pendingReturn a er r`: the expected revision was the stored one, and either an
    `Active` allocation became `PendingReturn` with `r` returnable atoms and the revision up by
    one, no other field changed, or a `PendingReturn` allocation already held `r` returnable
    atoms, or a `Swept` allocation was asked for zero; in the last two cases the allocation is
    returned as it was. -/
structure Refines (m : Model) : Prop where
  principal : ∀ b amount s r (withdraw : Bool) nb,
    m.principal b amount s r withdraw = ok (.Ok nb) →
    amount.val ≠ 0 ∧ m.sequence b = s ∧ m.bucketRev b = r ∧ m.keepB nb = m.keepB b ∧
    (if withdraw then (m.free nb).val + amount.val = (m.free b).val
     else (m.free nb).val = (m.free b).val + amount.val) ∧
    (m.sequence nb).val = (m.sequence b).val + 1 ∧
    (m.bucketRev nb).val = (m.bucketRev b).val + 1
  decrease : ∀ a er q na, m.decrease a er q = ok (.Ok na) →
    m.allocRev a = er ∧ q.val ≠ 0 ∧ q.val ≤ (m.required a).val ∧ m.required na = q ∧
    m.keepD na = m.keepD a ∧ (m.allocRev na).val = (m.allocRev a).val + 1
  pendingReturn : ∀ a er r na, m.pendingReturn a er r = ok (.Ok na) →
    m.allocRev a = er ∧
    ((m.status a = .Active ∧ m.status na = .PendingReturn ∧ m.returnable na = r ∧
        m.keepP na = m.keepP a ∧ (m.allocRev na).val = (m.allocRev a).val + 1) ∨
      (m.status a = .PendingReturn ∧ m.returnable a = r ∧ na = a) ∨
      (m.status a = .Swept ∧ r.val = 0 ∧ na = a))

end Interface.CrossCalls
