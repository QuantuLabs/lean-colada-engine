/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic

/-!
# Interface of the extracted cross-collateral moves of `cross.rs`

Interface of the extracted cross-collateral moves of `cross.rs`, programs/engine at commit
d8a4d29f (written at 8f7606dd, whose extraction of these moves is the same):
`candidate_cross_fund`, `_reserve_order`, `_cancel_order`, `_consume_order` and `_sweep`. The
bucket and allocation types are abstract, read through their atom and revision fields; what a
successful move does to those fields is stated, the other fields are not.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Cross

/-- The extracted moves, the two account types and the fields read from them. -/
structure Model where
  E : Type
  Bucket : Type
  Alloc : Type
  free : Bucket → Std.U64
  deployed : Bucket → Std.U64
  bucketRev : Bucket → Std.U64
  funded : Alloc → Std.U64
  required : Alloc → Std.U64
  returnable : Alloc → Std.U64
  allocRev : Alloc → Std.U64
  fund : Bucket → Alloc → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Bool →
    Result (core.result.Result (Bucket × Alloc) E)
  reserve : Bucket → Alloc → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Result (core.result.Result (Bucket × Alloc) E)
  cancel : Bucket → Alloc → Std.U64 → Std.U64 → Result (core.result.Result (Bucket × Alloc) E)
  consume : Bucket → Alloc → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Result (core.result.Result (Bucket × Alloc) E)
  sweep : Bucket → Alloc → Std.U64 → Std.U64 → Result (core.result.Result (Bucket × Alloc) E)

/-- When a move returns a new bucket `nb` and allocation `na`: the expected revisions `eb`, `ea`
    were the stored ones, and the atoms move as stated, with both revisions up by one (`sweep`
    may also return both accounts unchanged). -/
structure Refines (m : Model) : Prop where
  fund : ∀ b a eb ea f q (inc : Bool) nb na, m.fund b a eb ea f q inc = ok (.Ok (nb, na)) →
    m.bucketRev b = eb ∧ m.allocRev a = ea ∧ f ≠ 0#u64 ∧ q ≠ 0#u64 ∧ q.val ≤ f.val ∧
    (m.free nb).val + f.val = (m.free b).val ∧ (m.deployed nb).val = (m.deployed b).val + f.val ∧
    (m.bucketRev nb).val = (m.bucketRev b).val + 1 ∧
    (m.funded na).val = (if inc then (m.funded a).val else 0) + f.val ∧
    (m.required na).val = (if inc then (m.required a).val else 0) + q.val ∧
    (m.allocRev na).val = (m.allocRev a).val + 1
  reserve : ∀ b a eb ea f q nb na, m.reserve b a eb ea f q = ok (.Ok (nb, na)) →
    m.bucketRev b = eb ∧ m.allocRev a = ea ∧ f ≠ 0#u64 ∧ q ≠ 0#u64 ∧ q.val ≤ f.val ∧
    (m.free nb).val + f.val = (m.free b).val ∧ (m.deployed nb).val = (m.deployed b).val + f.val ∧
    (m.bucketRev nb).val = (m.bucketRev b).val + 1 ∧ m.funded na = f ∧ m.required na = q ∧
    (m.allocRev na).val = (m.allocRev a).val + 1
  cancel : ∀ b a eb ea nb na, m.cancel b a eb ea = ok (.Ok (nb, na)) →
    m.bucketRev b = eb ∧ m.allocRev a = ea ∧
    (m.free nb).val = (m.free b).val + (m.funded a).val ∧
    (m.deployed nb).val + (m.funded a).val = (m.deployed b).val ∧
    (m.bucketRev nb).val = (m.bucketRev b).val + 1 ∧
    m.funded na = 0#u64 ∧ m.required na = 0#u64 ∧ m.returnable na = 0#u64 ∧
    (m.allocRev na).val = (m.allocRev a).val + 1
  consume : ∀ b a eb ea f q nb na, m.consume b a eb ea f q = ok (.Ok (nb, na)) →
    m.bucketRev b = eb ∧ m.allocRev a = ea ∧ f ≠ 0#u64 ∧ q ≠ 0#u64 ∧ q.val ≤ f.val ∧
    (m.funded a).val ≤ (m.deployed b).val ∧ (f = m.funded a → nb = b) ∧
    (f ≠ m.funded a →
      (m.free nb).val + f.val = (m.free b).val + (m.funded a).val ∧
      (m.deployed nb).val + (m.funded a).val = (m.deployed b).val + f.val ∧
      (m.bucketRev nb).val = (m.bucketRev b).val + 1) ∧
    m.funded na = f ∧ m.required na = q ∧ (m.allocRev na).val = (m.allocRev a).val + 1
  sweep : ∀ b a eb ea nb na, m.sweep b a eb ea = ok (.Ok (nb, na)) →
    (nb = b ∧ na = a) ∨
    (m.bucketRev b = eb ∧ m.allocRev a = ea ∧
      (m.deployed nb).val + (m.funded a).val = (m.deployed b).val ∧
      (m.free nb).val = (m.free b).val + (m.returnable a).val ∧
      (m.bucketRev nb).val = (m.bucketRev b).val + 1 ∧
      m.funded na = 0#u64 ∧ m.required na = 0#u64 ∧ m.returnable na = 0#u64 ∧
      (m.allocRev na).val = (m.allocRev a).val + 1)

end Interface.Cross
