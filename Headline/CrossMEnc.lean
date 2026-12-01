/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CrossMEnc
public import Props.CrossMEnc

/-!
# Headline theorems on the eight extracted cross collateral moves with their two account encoders

Headline theorems on the eight extracted cross collateral moves with their two account
encoders (programs/engine at commit d8a4d29f), from `Interface.CrossMEnc` and
`Props/CrossMEnc.lean`: on accounts that pass their encoders' checks, no move is refused by an
encoder, and each returns exactly what `Spec/CrossM.lean` says; on a bucket, or an allocation's
keys, that fail them, every move that would write is refused with `InvalidAccountData`.

Rust source: `cross.rs` and `state/cross.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.CrossMEnc` gives it.

The theorems take the `Refines` statements of `Interface.CrossMEnc` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CrossMEnc
open Interface.CrossMEnc Spec.CrossM Spec.CrossMEnc

variable {m : Model}

/-! ## The encoders -/

/-- A bucket that passes its check comes back from its encoding as it is. -/
theorem encB_valid (h : Refines m) {c : m.B} (hc : m.bucketOk (m.keepB c) = true) :
    m.toModel.encB c = ok (.Ok c) := by
  obtain ⟨v, hv⟩ := h.encodeB_ok c hc
  unfold Interface.CrossM.Model.encB
  rw [hv, bind_tc_ok] <;> rfl

/-- A bucket that fails its check is refused by its encoding with `InvalidAccountData`. -/
theorem encB_invalid (h : Refines m) {c : m.B} (hc : m.bucketOk (m.keepB c) = false) :
    ∃ e, m.toModel.encB c = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨e, he, hcode⟩ := h.encodeB_err c hc
  refine ⟨e, ?_, hcode⟩
  unfold Interface.CrossM.Model.encB
  rw [he, bind_tc_ok] <;> rfl

/-- An allocation that passes its check comes back from its encoding as it is. -/
theorem encA_valid (h : Refines m) {c : m.A} (hk : m.allocKeysOk (m.keepA c) = true)
    (hs : statusOk (m.alloc c) = true) : m.toModel.encA c = ok (.Ok c) := by
  obtain ⟨v, hv⟩ := h.encodeA_ok c hk hs
  unfold Interface.CrossM.Model.encA
  rw [hv, bind_tc_ok] <;> rfl

/-- An allocation that fails its check is refused by its encoding with `InvalidAccountData`. -/
theorem encA_invalid (h : Refines m) {c : m.A}
    (hc : (m.allocKeysOk (m.keepA c) && statusOk (m.alloc c)) = false) :
    ∃ e, m.toModel.encA c = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨e, he, hcode⟩ := h.encodeA_err c hc
  refine ⟨e, ?_, hcode⟩
  unfold Interface.CrossM.Model.encA
  rw [he, bind_tc_ok] <;> rfl

/-- A bucket and an allocation that pass their checks come back from their encodings as they
    are. -/
theorem encBA_valid (h : Refines m) {cb : m.B} {ca : m.A} (hb : m.bucketOk (m.keepB cb) = true)
    (hk : m.allocKeysOk (m.keepA ca) = true) (hs : statusOk (m.alloc ca) = true) :
    m.toModel.encBA cb ca = ok (.Ok (cb, ca)) := by
  obtain ⟨v, hv⟩ := h.encodeB_ok cb hb
  obtain ⟨u, hu⟩ := h.encodeA_ok ca hk hs
  unfold Interface.CrossM.Model.encBA
  rw [hv, bind_tc_ok]
  dsimp only
  rw [hu, bind_tc_ok] <;> rfl

/-- A bucket that fails its check makes the encodings of a pair refused with
    `InvalidAccountData`, whatever the allocation. -/
theorem encBA_invalid_bucket (h : Refines m) {cb : m.B} (ca : m.A)
    (hb : m.bucketOk (m.keepB cb) = false) :
    ∃ e, m.toModel.encBA cb ca = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨e, he, hcode⟩ := h.encodeB_err cb hb
  refine ⟨e, ?_, hcode⟩
  unfold Interface.CrossM.Model.encBA
  rw [he, bind_tc_ok] <;> rfl

/-- A bucket that passes its check and an allocation that fails its own make the encodings of
    the pair refused with `InvalidAccountData`. -/
theorem encBA_invalid_alloc (h : Refines m) {cb : m.B} {ca : m.A}
    (hb : m.bucketOk (m.keepB cb) = true)
    (ha : (m.allocKeysOk (m.keepA ca) && statusOk (m.alloc ca)) = false) :
    ∃ e, m.toModel.encBA cb ca = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨v, hv⟩ := h.encodeB_ok cb hb
  obtain ⟨e, he, hcode⟩ := h.encodeA_err ca ha
  refine ⟨e, ?_, hcode⟩
  unfold Interface.CrossM.Model.encBA
  rw [hv, bind_tc_ok]
  dsimp only
  rw [he, bind_tc_ok] <;> rfl

/-! ## From the moves' statements to the moves with their encoders -/

theorem doneB_of_ansB (h : Refines m) {b : m.B} {x : Result (core.result.Result m.B m.E)}
    {s : Except Nat (Step Bucket)} (hb : m.bucketOk (m.keepB b) = true)
    (ha : m.toModel.AnsB b x s) : m.DoneB b x s := by
  match s, ha with
  | .error c, ha => exact ha
  | .ok (.write n), ⟨c, h1, h2, h3⟩ =>
    exact ⟨c, h1, h2, h3.trans (encB_valid h (h2 ▸ hb))⟩
  | .ok .same, ha => exact ha

theorem doneA_of_ansA (h : Refines m) {a : m.A} {x : Result (core.result.Result m.A m.E)}
    {s : Except Nat (Step Alloc)} (hk : m.allocKeysOk (m.keepA a) = true)
    (hs : ∀ na, s = .ok (.write na) → statusOk na = true) (ha : m.toModel.AnsA a x s) :
    m.DoneA a x s := by
  match s, ha, hs with
  | .error c, ha, _ => exact ha
  | .ok (.write n), ⟨c, h1, h2, h3⟩, hs =>
    exact ⟨c, h1, h2, h3.trans (encA_valid h (h2 ▸ hk) (h1 ▸ hs n rfl))⟩
  | .ok .same, ha, _ => exact ha

theorem doneBA_of_ansBA (h : Refines m) {b : m.B} {a : m.A}
    {x : Result (core.result.Result (m.B × m.A) m.E)} {s : Except Nat (Step (Bucket × Alloc))}
    (hb : m.bucketOk (m.keepB b) = true) (hk : m.allocKeysOk (m.keepA a) = true)
    (hs : ∀ nb na, s = .ok (.write (nb, na)) → statusOk na = true)
    (ha : m.toModel.AnsBA b a x s) : m.DoneBA b a x s := by
  match s, ha, hs with
  | .error c, ha, _ => exact ha
  | .ok (.write (nb, na)), ⟨cb, ca, h1, h2, h3, h4, h5⟩, hs =>
    exact ⟨cb, ca, h1, h2, h3, h4,
      h5.trans (encBA_valid h (h2 ▸ hb) (h4 ▸ hk) (h3 ▸ hs nb na rfl))⟩
  | .ok .same, ha, _ => exact ha

/-! ## On valid accounts: no refusal by an encoder -/

/-- On a bucket that passes its check, the principal move returns exactly what
    `Spec.CrossM.principal` says: its refusal, or the bucket it writes. -/
theorem principal_valid (h : Refines m) (b : m.B) (amount s r : Std.U64) (w : Bool)
    (hb : m.bucketOk (m.keepB b) = true) :
    m.DoneB b (m.principal b amount s r w)
      (principal (m.bucket b) amount.val s.val r.val w) :=
  doneB_of_ansB h hb (h.moves.principal b amount s r w)

/-- On a bucket that passes its check and an allocation whose keys pass theirs, a funding returns
    exactly what `Spec.CrossM.fund` says (the allocation it writes always passes the status
    rule). -/
theorem fund_valid (h : Refines m) (b : m.B) (a : m.A) (eb ea f q : Std.U64) (inc : Bool)
    (hb : m.bucketOk (m.keepB b) = true) (hk : m.allocKeysOk (m.keepA a) = true) :
    m.DoneBA b a (m.fund b a eb ea f q inc)
      (fund (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val inc) :=
  doneBA_of_ansBA h hb hk (fun _ _ hw => fund_status hw) (h.moves.fund b a eb ea f q inc)

/-- The same for a reservation. -/
theorem reserve_valid (h : Refines m) (b : m.B) (a : m.A) (eb ea f q : Std.U64)
    (hb : m.bucketOk (m.keepB b) = true) (hk : m.allocKeysOk (m.keepA a) = true) :
    m.DoneBA b a (m.reserve b a eb ea f q)
      (reserve (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val) :=
  doneBA_of_ansBA h hb hk (fun _ _ hw => reserve_status hw) (h.moves.reserve b a eb ea f q)

/-- The same for a cancellation. -/
theorem cancel_valid (h : Refines m) (b : m.B) (a : m.A) (eb ea : Std.U64)
    (hb : m.bucketOk (m.keepB b) = true) (hk : m.allocKeysOk (m.keepA a) = true) :
    m.DoneBA b a (m.cancel b a eb ea) (cancel (m.bucket b) (m.alloc a) eb.val ea.val) :=
  doneBA_of_ansBA h hb hk (fun _ _ hw => cancel_status hw) (h.moves.cancel b a eb ea)

/-- The same for a sweep. -/
theorem sweep_valid (h : Refines m) (b : m.B) (a : m.A) (eb ea : Std.U64)
    (hb : m.bucketOk (m.keepB b) = true) (hk : m.allocKeysOk (m.keepA a) = true) :
    m.DoneBA b a (m.sweep b a eb ea) (sweep (m.bucket b) (m.alloc a) eb.val ea.val) :=
  doneBA_of_ansBA h hb hk (fun _ _ hw => sweep_status hw) (h.moves.sweep b a eb ea)

/-- On a bucket that passes its check and an allocation that passes its own (keys and status
    rule), a consumption returns exactly what `Spec.CrossM.consume` says. -/
theorem consume_valid (h : Refines m) (b : m.B) (a : m.A) (eb ea f q : Std.U64)
    (hb : m.bucketOk (m.keepB b) = true) (hk : m.allocKeysOk (m.keepA a) = true)
    (hs : statusOk (m.alloc a) = true) :
    m.DoneBA b a (m.consume b a eb ea f q)
      (consume (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val) :=
  doneBA_of_ansBA h hb hk (fun _ _ hw => consume_status hs hw) (h.moves.consume b a eb ea f q)

/-- On an allocation that passes its check, a decrease returns exactly what
    `Spec.CrossM.decrease` says. -/
theorem decrease_valid (h : Refines m) (a : m.A) (er q : Std.U64)
    (hk : m.allocKeysOk (m.keepA a) = true) (hs : statusOk (m.alloc a) = true) :
    m.DoneA a (m.decrease a er q) (decrease (m.alloc a) er.val q.val) :=
  doneA_of_ansA h hk (fun _ hw => decrease_status hs hw) (h.moves.decrease a er q)

/-- On an allocation that passes its check, a pending return returns exactly what
    `Spec.CrossM.pendingReturn` says. -/
theorem pendingReturn_valid (h : Refines m) (a : m.A) (er r : Std.U64)
    (hk : m.allocKeysOk (m.keepA a) = true) (hs : statusOk (m.alloc a) = true) :
    m.DoneA a (m.pendingReturn a er r) (pendingReturn (m.alloc a) er.val r.val) :=
  doneA_of_ansA h hk (fun _ hw => pendingReturn_status hs hw) (h.moves.pendingReturn a er r)

/-! ## On accounts that fail their checks: `InvalidAccountData` wherever a move would write -/

theorem ansB_invalid (h : Refines m) {b : m.B} {x : Result (core.result.Result m.B m.E)}
    {n : Bucket} (hb : m.bucketOk (m.keepB b) = false) (ha : m.toModel.AnsB b x (.ok (.write n))) :
    ∃ e, x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨c, _, h2, h3⟩ := ha
  rw [h3]
  exact encB_invalid h (h2 ▸ hb)

theorem ansA_invalid (h : Refines m) {a : m.A} {x : Result (core.result.Result m.A m.E)}
    {n : Alloc} (hk : m.allocKeysOk (m.keepA a) = false)
    (ha : m.toModel.AnsA a x (.ok (.write n))) :
    ∃ e, x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨c, _, h2, h3⟩ := ha
  rw [h3]
  refine encA_invalid h ?_
  rw [h2, hk, Bool.false_and]

theorem ansBA_invalid_bucket (h : Refines m) {b : m.B} {a : m.A}
    {x : Result (core.result.Result (m.B × m.A) m.E)} {nb : Bucket} {na : Alloc}
    (hb : m.bucketOk (m.keepB b) = false) (ha : m.toModel.AnsBA b a x (.ok (.write (nb, na)))) :
    ∃ e, x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨cb, ca, _, h2, _, _, h5⟩ := ha
  rw [h5]
  exact encBA_invalid_bucket h ca (h2 ▸ hb)

theorem ansBA_invalid_alloc (h : Refines m) {b : m.B} {a : m.A}
    {x : Result (core.result.Result (m.B × m.A) m.E)} {nb : Bucket} {na : Alloc}
    (hb : m.bucketOk (m.keepB b) = true) (hk : m.allocKeysOk (m.keepA a) = false)
    (ha : m.toModel.AnsBA b a x (.ok (.write (nb, na)))) :
    ∃ e, x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨cb, ca, _, h2, _, h4, h5⟩ := ha
  rw [h5]
  refine encBA_invalid_alloc h (h2 ▸ hb) ?_
  rw [h4, hk, Bool.false_and]

/-- On a bucket that fails its check, a principal move that `Spec.CrossM.principal` lets
    write is refused with `InvalidAccountData`. -/
theorem principal_invalid (h : Refines m) {b : m.B} {amount s r : Std.U64} {w : Bool}
    {n : Bucket} (hb : m.bucketOk (m.keepB b) = false)
    (hw : principal (m.bucket b) amount.val s.val r.val w = .ok (.write n)) :
    ∃ e, m.principal b amount s r w = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have ha := h.moves.principal b amount s r w
  rw [hw] at ha
  exact ansB_invalid h hb ha

/-- On a bucket that fails its check, a funding that `Spec.CrossM.fund` lets write is
    refused with `InvalidAccountData`; so is one on a valid bucket with an allocation whose keys
    fail theirs. -/
theorem fund_invalid (h : Refines m) {b : m.B} {a : m.A} {eb ea f q : Std.U64} {inc : Bool}
    {nb : Bucket} {na : Alloc}
    (hw : fund (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val inc = .ok (.write (nb, na)))
    (hbad : m.bucketOk (m.keepB b) = false ∨ m.allocKeysOk (m.keepA a) = false) :
    ∃ e, m.fund b a eb ea f q inc = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have ha := h.moves.fund b a eb ea f q inc
  rw [hw] at ha
  cases hbk : m.bucketOk (m.keepB b)
  · exact ansBA_invalid_bucket h hbk ha
  · exact ansBA_invalid_alloc h hbk (hbad.resolve_left (by rw [hbk]; decide)) ha

/-- The same for a reservation. -/
theorem reserve_invalid (h : Refines m) {b : m.B} {a : m.A} {eb ea f q : Std.U64} {nb : Bucket}
    {na : Alloc}
    (hw : reserve (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val = .ok (.write (nb, na)))
    (hbad : m.bucketOk (m.keepB b) = false ∨ m.allocKeysOk (m.keepA a) = false) :
    ∃ e, m.reserve b a eb ea f q = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have ha := h.moves.reserve b a eb ea f q
  rw [hw] at ha
  cases hbk : m.bucketOk (m.keepB b)
  · exact ansBA_invalid_bucket h hbk ha
  · exact ansBA_invalid_alloc h hbk (hbad.resolve_left (by rw [hbk]; decide)) ha

/-- The same for a cancellation. -/
theorem cancel_invalid (h : Refines m) {b : m.B} {a : m.A} {eb ea : Std.U64} {nb : Bucket}
    {na : Alloc} (hw : cancel (m.bucket b) (m.alloc a) eb.val ea.val = .ok (.write (nb, na)))
    (hbad : m.bucketOk (m.keepB b) = false ∨ m.allocKeysOk (m.keepA a) = false) :
    ∃ e, m.cancel b a eb ea = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have ha := h.moves.cancel b a eb ea
  rw [hw] at ha
  cases hbk : m.bucketOk (m.keepB b)
  · exact ansBA_invalid_bucket h hbk ha
  · exact ansBA_invalid_alloc h hbk (hbad.resolve_left (by rw [hbk]; decide)) ha

/-- The same for a consumption. -/
theorem consume_invalid (h : Refines m) {b : m.B} {a : m.A} {eb ea f q : Std.U64} {nb : Bucket}
    {na : Alloc}
    (hw : consume (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val = .ok (.write (nb, na)))
    (hbad : m.bucketOk (m.keepB b) = false ∨ m.allocKeysOk (m.keepA a) = false) :
    ∃ e, m.consume b a eb ea f q = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have ha := h.moves.consume b a eb ea f q
  rw [hw] at ha
  cases hbk : m.bucketOk (m.keepB b)
  · exact ansBA_invalid_bucket h hbk ha
  · exact ansBA_invalid_alloc h hbk (hbad.resolve_left (by rw [hbk]; decide)) ha

/-- The same for a sweep that writes. -/
theorem sweep_invalid (h : Refines m) {b : m.B} {a : m.A} {eb ea : Std.U64} {nb : Bucket}
    {na : Alloc} (hw : sweep (m.bucket b) (m.alloc a) eb.val ea.val = .ok (.write (nb, na)))
    (hbad : m.bucketOk (m.keepB b) = false ∨ m.allocKeysOk (m.keepA a) = false) :
    ∃ e, m.sweep b a eb ea = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have ha := h.moves.sweep b a eb ea
  rw [hw] at ha
  cases hbk : m.bucketOk (m.keepB b)
  · exact ansBA_invalid_bucket h hbk ha
  · exact ansBA_invalid_alloc h hbk (hbad.resolve_left (by rw [hbk]; decide)) ha

/-- On an allocation whose keys fail their check, a decrease that `Spec.CrossM.decrease`
    lets write is refused with `InvalidAccountData`. -/
theorem decrease_invalid (h : Refines m) {a : m.A} {er q : Std.U64} {n : Alloc}
    (hk : m.allocKeysOk (m.keepA a) = false)
    (hw : decrease (m.alloc a) er.val q.val = .ok (.write n)) :
    ∃ e, m.decrease a er q = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have ha := h.moves.decrease a er q
  rw [hw] at ha
  exact ansA_invalid h hk ha

/-- The same for a pending return that writes. -/
theorem pendingReturn_invalid (h : Refines m) {a : m.A} {er r : Std.U64} {n : Alloc}
    (hk : m.allocKeysOk (m.keepA a) = false)
    (hw : pendingReturn (m.alloc a) er.val r.val = .ok (.write n)) :
    ∃ e, m.pendingReturn a er r = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have ha := h.moves.pendingReturn a er r
  rw [hw] at ha
  exact ansA_invalid h hk ha

end Headline.CrossMEnc
