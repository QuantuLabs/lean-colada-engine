/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Headline.CrossMEnc
public import Spec.CrossMWrite

/-!
# The eight cross moves with their account encoders, on every input

For any model that refines `Interface.CrossMEnc` (the eight moves of `cross.rs` and the two
account encoders of `state/cross.rs`, programs/engine at program commit 5b65de6c), one theorem
per move, with no premise on its inputs: the move returns exactly what `Spec.CrossMWrite` says,
the refusals of its encoders included. A refusal is stated by its code; a write by the account
whose fields read are the written ones and whose other fields are those of the input; an answer
without a write by the input itself.

Each statement composes the move's statement of `Interface.CrossM` with the encoders' answers of
`Interface.CrossMEnc`; nothing is assumed about what an encoder returns. The statements on the
extracted functions themselves are made where the extraction is shown to refine
`Interface.CrossMEnc`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CrossMWrite
open Interface.CrossMEnc Spec.CrossM Spec.CrossMEnc Spec.CrossMWrite Headline.CrossMEnc

variable {m : Model}

/-- A move on a bucket whose statement of `Interface.CrossM` answers `s` returns what
    `checkB` makes of `s` with the bucket's own check. -/
theorem doneB_check (h : Refines m) {b : m.B} {x : Result (core.result.Result m.B m.E)}
    {s : Except Nat (Step Bucket)} (ha : m.toModel.AnsB b x s) :
    m.DoneB b x (checkB (m.bucketOk (m.keepB b)) s) := by
  match s, ha with
  | .error c, ha => exact ha
  | .ok .same, ha => exact ha
  | .ok (.write n), ⟨c, h1, h2, h3⟩ =>
    cases hb : m.bucketOk (m.keepB b) with
    | false =>
      simp only [checkB, Bool.false_eq_true, ↓reduceIte]
      rw [h3]
      exact encB_invalid h (h2 ▸ hb)
    | true =>
      simp only [checkB, ↓reduceIte]
      exact ⟨c, h1, h2, h3.trans (encB_valid h (h2 ▸ hb))⟩

/-- A move on an allocation whose statement of `Interface.CrossM` answers `s` returns what
    `checkA` makes of `s` with the allocation's own key check. -/
theorem doneA_check (h : Refines m) {a : m.A} {x : Result (core.result.Result m.A m.E)}
    {s : Except Nat (Step Alloc)} (ha : m.toModel.AnsA a x s) :
    m.DoneA a x (checkA (m.allocKeysOk (m.keepA a)) s) := by
  match s, ha with
  | .error c, ha => exact ha
  | .ok .same, ha => exact ha
  | .ok (.write n), ⟨c, h1, h2, h3⟩ =>
    cases hk : (m.allocKeysOk (m.keepA a) && statusOk n) with
    | false =>
      simp only [checkA, hk, Bool.false_eq_true, ↓reduceIte]
      rw [h3]
      exact encA_invalid h (by rw [h2, h1]; exact hk)
    | true =>
      simp only [checkA, hk, ↓reduceIte]
      obtain ⟨hk1, hs1⟩ := Bool.and_eq_true_iff.mp hk
      exact ⟨c, h1, h2, h3.trans (encA_valid h (h2 ▸ hk1) (h1 ▸ hs1))⟩

/-- A move on a bucket and an allocation whose statement of `Interface.CrossM` answers `s`
    returns what `checkBA` makes of `s` with the bucket's check and the allocation's key
    check. -/
theorem doneBA_check (h : Refines m) {b : m.B} {a : m.A}
    {x : Result (core.result.Result (m.B × m.A) m.E)} {s : Except Nat (Step (Bucket × Alloc))}
    (ha : m.toModel.AnsBA b a x s) :
    m.DoneBA b a x (checkBA (m.bucketOk (m.keepB b)) (m.allocKeysOk (m.keepA a)) s) := by
  match s, ha with
  | .error c, ha => exact ha
  | .ok .same, ha => exact ha
  | .ok (.write (nb, na)), ⟨cb, ca, h1, h2, h3, h4, h5⟩ =>
    cases hb : m.bucketOk (m.keepB b) with
    | false =>
      simp only [checkBA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [h5]
      exact encBA_invalid_bucket h ca (h2 ▸ hb)
    | true =>
      cases hk : (m.allocKeysOk (m.keepA a) && statusOk na) with
      | false =>
        simp only [checkBA, Bool.true_and, hk, Bool.false_eq_true, ↓reduceIte]
        rw [h5]
        exact encBA_invalid_alloc h (h2 ▸ hb) (by rw [h4, h3]; exact hk)
      | true =>
        simp only [checkBA, Bool.true_and, hk, ↓reduceIte]
        obtain ⟨hk1, hs1⟩ := Bool.and_eq_true_iff.mp hk
        exact ⟨cb, ca, h1, h2, h3, h4,
          h5.trans (encBA_valid h (h2 ▸ hb) (h4 ▸ hk1) (h3 ▸ hs1))⟩

/-- `candidate_cross_principal`, on every bucket and argument: exactly what
    `Spec.CrossMWrite.principal` says. -/
theorem principal_done (h : Refines m) (b : m.B) (amount s r : Std.U64) (w : Bool) :
    m.DoneB b (m.principal b amount s r w)
      (Spec.CrossMWrite.principal (m.bucketOk (m.keepB b)) (m.bucket b) amount.val s.val r.val
        w) :=
  doneB_check h (h.moves.principal b amount s r w)

/-- `candidate_cross_fund`, on every bucket, allocation and argument: exactly what
    `Spec.CrossMWrite.fund` says. -/
theorem fund_done (h : Refines m) (b : m.B) (a : m.A) (eb ea f q : Std.U64) (inc : Bool) :
    m.DoneBA b a (m.fund b a eb ea f q inc)
      (Spec.CrossMWrite.fund (m.bucketOk (m.keepB b)) (m.allocKeysOk (m.keepA a)) (m.bucket b)
        (m.alloc a) eb.val ea.val f.val q.val inc) :=
  doneBA_check h (h.moves.fund b a eb ea f q inc)

/-- `candidate_cross_reserve_order`, on every bucket, allocation and argument: exactly what
    `Spec.CrossMWrite.reserve` says. -/
theorem reserve_done (h : Refines m) (b : m.B) (a : m.A) (eb ea f q : Std.U64) :
    m.DoneBA b a (m.reserve b a eb ea f q)
      (Spec.CrossMWrite.reserve (m.bucketOk (m.keepB b)) (m.allocKeysOk (m.keepA a))
        (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val) :=
  doneBA_check h (h.moves.reserve b a eb ea f q)

/-- `candidate_cross_cancel_order`, on every bucket, allocation and argument: exactly what
    `Spec.CrossMWrite.cancel` says. -/
theorem cancel_done (h : Refines m) (b : m.B) (a : m.A) (eb ea : Std.U64) :
    m.DoneBA b a (m.cancel b a eb ea)
      (Spec.CrossMWrite.cancel (m.bucketOk (m.keepB b)) (m.allocKeysOk (m.keepA a))
        (m.bucket b) (m.alloc a) eb.val ea.val) :=
  doneBA_check h (h.moves.cancel b a eb ea)

/-- `candidate_cross_consume_order`, on every bucket, allocation and argument: exactly what
    `Spec.CrossMWrite.consume` says. -/
theorem consume_done (h : Refines m) (b : m.B) (a : m.A) (eb ea f q : Std.U64) :
    m.DoneBA b a (m.consume b a eb ea f q)
      (Spec.CrossMWrite.consume (m.bucketOk (m.keepB b)) (m.allocKeysOk (m.keepA a))
        (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val) :=
  doneBA_check h (h.moves.consume b a eb ea f q)

/-- `candidate_cross_decrease`, on every allocation and argument: exactly what
    `Spec.CrossMWrite.decrease` says. -/
theorem decrease_done (h : Refines m) (a : m.A) (er q : Std.U64) :
    m.DoneA a (m.decrease a er q)
      (Spec.CrossMWrite.decrease (m.allocKeysOk (m.keepA a)) (m.alloc a) er.val q.val) :=
  doneA_check h (h.moves.decrease a er q)

/-- `candidate_cross_pending_return`, on every allocation and argument: exactly what
    `Spec.CrossMWrite.pendingReturn` says. -/
theorem pendingReturn_done (h : Refines m) (a : m.A) (er r : Std.U64) :
    m.DoneA a (m.pendingReturn a er r)
      (Spec.CrossMWrite.pendingReturn (m.allocKeysOk (m.keepA a)) (m.alloc a) er.val r.val) :=
  doneA_check h (h.moves.pendingReturn a er r)

/-- `candidate_cross_sweep`, on every bucket, allocation and argument: exactly what
    `Spec.CrossMWrite.sweep` says. -/
theorem sweep_done (h : Refines m) (b : m.B) (a : m.A) (eb ea : Std.U64) :
    m.DoneBA b a (m.sweep b a eb ea)
      (Spec.CrossMWrite.sweep (m.bucketOk (m.keepB b)) (m.allocKeysOk (m.keepA a))
        (m.bucket b) (m.alloc a) eb.val ea.val) :=
  doneBA_check h (h.moves.sweep b a eb ea)

/-! ## The specification on concrete inputs -/

/-- A deposit of 1 on an empty bucket that passes its check writes 1 free atom and moves the
    sequence and the revision to 1. -/
theorem principal_deposit_writes :
    Spec.CrossMWrite.principal true ⟨0, 0, 0, 0⟩ 1 0 0 false = .ok (.write ⟨1, 0, 1, 1⟩) :=
  rfl

/-- The same deposit on a bucket that fails its check is refused with `InvalidAccountData`. -/
theorem principal_deposit_invalid_bucket :
    Spec.CrossMWrite.principal false ⟨0, 0, 0, 0⟩ 1 0 0 false = .error INVALID_ACCOUNT_DATA :=
  rfl

/-- A consumption that keeps the basis of a `Reserved` allocation holding returnable atoms
    writes an `Active` allocation that fails the status rule: refused with `InvalidAccountData`,
    although `Spec.CrossM.consume` writes it. -/
theorem consume_status_refused :
    Spec.CrossM.consume ⟨0, 1, 0, 0⟩ ⟨.reserved, 1, 1, 1, 0⟩ 0 0 1 1 =
        .ok (.write (⟨0, 1, 0, 0⟩, ⟨.active, 1, 1, 1, 1⟩)) ∧
      Spec.CrossMWrite.consume true true ⟨0, 1, 0, 0⟩ ⟨.reserved, 1, 1, 1, 0⟩ 0 0 1 1 =
        .error INVALID_ACCOUNT_DATA :=
  ⟨rfl, rfl⟩

end Headline.CrossMWrite
