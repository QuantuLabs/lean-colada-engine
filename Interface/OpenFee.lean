/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.OpenFee

/-!
# Interface of the Open fee of `accounting/position.rs` at the program candidate d8a4d29f

Interface of the Open fee of `accounting/position.rs` at the program candidate d8a4d29f:
`candidate_open_pool_fee` (:4), `candidate_open_allocation_with_pool_fee` (:103) and
`candidate_increase_allocation_with_pool_fee` (:186). The accounts and the candidates are
abstract. A market margin is read through the fields the three functions read or write (`rdG`,
as in `Interface/OpenAllocation.lean`), its creator fee share (`share`) and the rest of its fields
(`idG`); a trader bucket through four fields (`rdT`) and the rest (`idT`); a position through the
fields its shape check reads (`pos`) and its allocated atoms (`posAlloc`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OpenFee
open RealSpec.OpenAllocation Spec.OpenFee

/-- The three extracted functions and their readers. `same` is the test that a margin and a bucket
    name the same market, incarnation, collateral descriptor and descriptor hash. An allocation
    candidate holds a margin (`margin`) and a bucket (`bucket`); a fee candidate holds a margin
    (`outMargin`), a bucket (`outBucket`), the charge in quote units (`quote`), the debit, and the
    protocol and creator atoms. -/
structure Model where
  E : Type
  code : E → Nat
  G : Type
  T : Type
  P : Type
  A : Type
  O : Type
  IdG : Type
  IdT : Type
  rdG : G → Margin
  rdT : T → Bucket
  share : G → Std.U16
  idG : G → IdG
  idT : T → IdT
  same : G → T → Bool
  pos : P → RealSpec.PositionShape.Pos
  posAlloc : P → Std.U64
  margin : A → G
  bucket : A → T
  outMargin : O → G
  outBucket : O → T
  quote : O → Std.U64
  debit : O → Std.U64
  protocol : O → Std.U64
  creator : O → Std.U64
  candidate_open_pool_fee : A → Std.U64 → Std.U64 → Std.U16 → Std.U16 → Std.U128 → Std.U128 →
    Std.U8 → Result (core.result.Result O E)
  candidate_open_allocation_with_pool_fee : G → T → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Std.U16 → Std.U16 → Std.U128 → Std.U128 → Std.U8 → Result (core.result.Result O E)
  candidate_increase_allocation_with_pool_fee : G → T → P → Std.U64 → Std.U64 → Std.U64 →
    Std.U64 → Std.U16 → Std.U16 → Std.U128 → Std.U128 → Std.U8 → Result (core.result.Result O E)

/-- A fee candidate read as its margin, its bucket and what it charges. -/
def Model.rdO (m : Model) (o : m.O) : Margin × Bucket × Charge :=
  (m.rdG (m.outMargin o), m.rdT (m.outBucket o),
    ⟨(m.quote o).val, (m.debit o).val, (m.protocol o).val, (m.creator o).val⟩)

/-- A fee candidate keeps, of the margin `g` and the bucket `t`, every field that none of the three
    functions writes, and the creator fee share. -/
def Model.Keeps (m : Model) (o : m.O) (g : m.G) (t : m.T) : Prop :=
  m.idG (m.outMargin o) = m.idG g ∧ m.idT (m.outBucket o) = m.idT t ∧
    m.share (m.outMargin o) = m.share g

/-- The statements: on every input each function returns, and its answer, a refusal with its code
    or a candidate read through `rdO`, is the one of its specification (`poolFee`, `openWithFee`,
    `increaseWithFee`); a candidate keeps the other fields of the accounts given. -/
structure Refines (m : Model) : Prop where
  pool_fee : ∀ a n c tf ps plo phi dec,
    Interface.Refines m.code (m.candidate_open_pool_fee a n c tf ps plo phi dec) m.rdO
      (poolFee (m.rdG (m.margin a)) (m.rdT (m.bucket a)) (m.share (m.margin a)).val n.val c.val
        tf.val ps.val plo.val phi.val dec.val)
  pool_fee_keeps : ∀ a n c tf ps plo phi dec o,
    m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Ok o) →
      m.Keeps o (m.margin a) (m.bucket a)
  open_with_fee : ∀ g t vault a n c tf ps plo phi dec,
    Interface.Refines m.code
      (m.candidate_open_allocation_with_pool_fee g t vault a n c tf ps plo phi dec) m.rdO
      (openWithFee (m.rdG g) (m.rdT t) (m.same g t) (m.share g).val vault.val a.val n.val c.val
        tf.val ps.val plo.val phi.val dec.val)
  open_keeps : ∀ g t vault a n c tf ps plo phi dec o,
    m.candidate_open_allocation_with_pool_fee g t vault a n c tf ps plo phi dec = ok (.Ok o) →
      m.Keeps o g t
  increase_with_fee : ∀ g t p vault a n c tf ps plo phi dec,
    Interface.Refines m.code
      (m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec) m.rdO
      (increaseWithFee (m.rdG g) (m.rdT t) (m.same g t) (RealSpec.PositionShape.shape (m.pos p))
        (m.posAlloc p).val (m.share g).val vault.val a.val n.val c.val tf.val ps.val plo.val
        phi.val dec.val)
  increase_keeps : ∀ g t p vault a n c tf ps plo phi dec o,
    m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec =
      ok (.Ok o) → m.Keeps o g t

end Interface.OpenFee
