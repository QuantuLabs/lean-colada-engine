/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.CrossM

/-!
# Interface of the eight extracted cross collateral moves of `cross.rs`

Interface of the eight extracted cross collateral moves of `cross.rs` (programs/engine at
commit d8a4d29f), stated on every input: each move is its specification in `Spec/CrossM.lean`,
refusals included. A bucket and an allocation are abstract, read through the fields the moves
read and write (`bucket`, `alloc`) and through the rest of their fields (`keepB`, `keepA`); the
two readers of an account determine it. The account encoders `CrossBucketVNext::encode` and
`CrossAllocationVNext::encode` are functions of the program outside the extraction: they are
abstract here, and the statements hold whatever they return.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CrossM
open Spec.CrossM

/-- The extracted moves and the two encoders, with an abstract `EngineError` `E` read through
    `code`, abstract buckets `B` and allocations `A`, the encoders' bytes `BB` and `AB`, and the
    types `KB` and `KA` of the fields the moves neither read nor write. -/
structure Model where
  E : Type
  code : E → Nat
  B : Type
  A : Type
  BB : Type
  AB : Type
  KB : Type
  KA : Type
  bucket : B → Bucket
  alloc : A → Alloc
  keepB : B → KB
  keepA : A → KA
  encodeB : B → Result (core.result.Result BB E)
  encodeA : A → Result (core.result.Result AB E)
  principal : B → Std.U64 → Std.U64 → Std.U64 → Bool → Result (core.result.Result B E)
  fund : B → A → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Bool →
    Result (core.result.Result (B × A) E)
  reserve : B → A → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Result (core.result.Result (B × A) E)
  cancel : B → A → Std.U64 → Std.U64 → Result (core.result.Result (B × A) E)
  consume : B → A → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Result (core.result.Result (B × A) E)
  decrease : A → Std.U64 → Std.U64 → Result (core.result.Result A E)
  pendingReturn : A → Std.U64 → Std.U64 → Result (core.result.Result A E)
  sweep : B → A → Std.U64 → Std.U64 → Result (core.result.Result (B × A) E)

/-- The bucket `c` after its encoding: `c` when the encoder answers `Ok`, the encoder's error when
    it answers `Err`. -/
def Model.encB (m : Model) (c : m.B) : Result (core.result.Result m.B m.E) := do
  let x ← m.encodeB c
  match x with
  | .Ok _ => ok (.Ok c)
  | .Err e => ok (.Err e)

/-- The allocation `c` after its encoding. -/
def Model.encA (m : Model) (c : m.A) : Result (core.result.Result m.A m.E) := do
  let x ← m.encodeA c
  match x with
  | .Ok _ => ok (.Ok c)
  | .Err e => ok (.Err e)

/-- The bucket `cb` and the allocation `ca` after their encodings, the bucket first: the pair
    when both encoders answer `Ok`, the first error otherwise. -/
def Model.encBA (m : Model) (cb : m.B) (ca : m.A) :
    Result (core.result.Result (m.B × m.A) m.E) := do
  let x ← m.encodeB cb
  match x with
  | .Ok _ =>
    let y ← m.encodeA ca
    match y with
    | .Ok _ => ok (.Ok (cb, ca))
    | .Err e => ok (.Err e)
  | .Err e => ok (.Err e)

/-- What a move on the bucket `b` returns when the specification answers `s`: an error of code
    `c`; or, for the written fields `n`, a bucket whose fields read are `n` and whose other
    fields are those of `b`, after its encoding; or `b` itself. -/
def Model.AnsB (m : Model) (b : m.B) (x : Result (core.result.Result m.B m.E)) :
    Except Nat (Step Bucket) → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok (.write n) => ∃ c, m.bucket c = n ∧ m.keepB c = m.keepB b ∧ x = m.encB c
  | .ok .same => x = ok (.Ok b)

/-- What a move on the allocation `a` returns when the specification answers `s`. -/
def Model.AnsA (m : Model) (a : m.A) (x : Result (core.result.Result m.A m.E)) :
    Except Nat (Step Alloc) → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok (.write n) => ∃ c, m.alloc c = n ∧ m.keepA c = m.keepA a ∧ x = m.encA c
  | .ok .same => x = ok (.Ok a)

/-- What a move on the bucket `b` and the allocation `a` returns when the specification answers
    `s`: an error of code `c`; or, for the written fields `(nb, na)`, a bucket and an allocation
    whose fields read are `nb` and `na` and whose other fields are those of `b` and `a`, after
    their encodings; or `(b, a)` itself. -/
def Model.AnsBA (m : Model) (b : m.B) (a : m.A) (x : Result (core.result.Result (m.B × m.A) m.E)) :
    Except Nat (Step (Bucket × Alloc)) → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok (.write (nb, na)) => ∃ cb ca, m.bucket cb = nb ∧ m.keepB cb = m.keepB b ∧
      m.alloc ca = na ∧ m.keepA ca = m.keepA a ∧ x = m.encBA cb ca
  | .ok .same => x = ok (.Ok (b, a))

/-- The two readers of an account determine it; the fields read are values of `u64`; and each
    move is its specification in `Spec.CrossM` on every bucket, allocation and argument. -/
structure Refines (m : Model) : Prop where
  bucket_ext : ∀ c c', m.bucket c = m.bucket c' → m.keepB c = m.keepB c' → c = c'
  alloc_ext : ∀ c c', m.alloc c = m.alloc c' → m.keepA c = m.keepA c' → c = c'
  bucket_lt : ∀ b, (m.bucket b).free ≤ U64_MAX ∧ (m.bucket b).deployed ≤ U64_MAX ∧
    (m.bucket b).sequence ≤ U64_MAX ∧ (m.bucket b).revision ≤ U64_MAX
  alloc_lt : ∀ a, (m.alloc a).funded ≤ U64_MAX ∧ (m.alloc a).required ≤ U64_MAX ∧
    (m.alloc a).returnable ≤ U64_MAX ∧ (m.alloc a).revision ≤ U64_MAX
  principal : ∀ b (amount s r : Std.U64) (withdraw : Bool),
    m.AnsB b (m.principal b amount s r withdraw)
      (principal (m.bucket b) amount.val s.val r.val withdraw)
  fund : ∀ b a (eb ea f q : Std.U64) (increase : Bool),
    m.AnsBA b a (m.fund b a eb ea f q increase)
      (fund (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val increase)
  reserve : ∀ b a (eb ea f q : Std.U64),
    m.AnsBA b a (m.reserve b a eb ea f q)
      (reserve (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val)
  cancel : ∀ b a (eb ea : Std.U64),
    m.AnsBA b a (m.cancel b a eb ea) (cancel (m.bucket b) (m.alloc a) eb.val ea.val)
  consume : ∀ b a (eb ea f q : Std.U64),
    m.AnsBA b a (m.consume b a eb ea f q)
      (consume (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val)
  decrease : ∀ a (er q : Std.U64),
    m.AnsA a (m.decrease a er q) (decrease (m.alloc a) er.val q.val)
  pendingReturn : ∀ a (er r : Std.U64),
    m.AnsA a (m.pendingReturn a er r) (pendingReturn (m.alloc a) er.val r.val)
  sweep : ∀ b a (eb ea : Std.U64),
    m.AnsBA b a (m.sweep b a eb ea) (sweep (m.bucket b) (m.alloc a) eb.val ea.val)

end Interface.CrossM
