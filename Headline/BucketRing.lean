/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.BucketRing
public import Headline.BucketApply

/-!
# Headline theorems on the exit steps of `Interface.BucketRing`

Headline theorems on the exit steps of `Interface.BucketRing`: the statements of
`Headline/BucketApply.lean` with the ring applier and the margin encoder they call, with no
hypothesis on either. The rings a step writes are those `Interface.RingClaim.applyPlan` gives
on the bucket's rings and the step's ring plans, whose holdings `Headline/RingClaim.lean`
states.

Rust source: `accounting/close.rs`, `accounting/terminal.rs` and `state/accounts.rs` under
`programs/engine/src` at commit d8a4d29f, as `Interface.BucketRing` gives it.

The theorems take the `Refines` statements of `Interface.BucketRing` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.deprecated false

namespace Headline.BucketRing
open Interface.BucketRing RealSpec.BucketApply
open Interface.RingClaim (applyPlan)
open Interface.BucketApply (Lifecycle)

variable {m : Model}

/-- A full close whose two ring plans fit writes the plan's free atoms, no allocated atom, no open
    unsettled position, the plan's revision and the two rings `applyPlan` gives, and no other
    field. -/
theorem close_full_answer (h : Refines m) (b : m.B) (l : m.L) (ho : Fits (m.rdP (m.lOwner l)))
    (hf : Fits (m.rdP (m.lFee l))) :
    ∃ nb, m.apply_live_close_full_bucket_plan b l = ok nb ∧ m.free nb = m.lFree l ∧
      (m.allocated nb).val = 0 ∧ (m.unsettled nb).val = 0 ∧ m.rev nb = m.lRev l ∧
      side (m.owner nb) = applyPlan (side (m.owner b)) (m.rdP (m.lOwner l)) ∧
      side (m.fee nb) = applyPlan (side (m.fee b)) (m.rdP (m.lFee l)) ∧ m.keep nb = m.keep b := by
  obtain ⟨o, ho', hso⟩ := h.ring _ _ ho
  obtain ⟨f, hf', hsf⟩ := h.ring _ _ hf
  obtain ⟨nb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.base.close_full b l o f ho' hf'
  exact ⟨nb, h1, h2, h3, h4, h5, h6 ▸ hso, h7 ▸ hsf, h8⟩

/-- A full close whose owner or fee ring plan does not fit panics. -/
theorem close_full_panics (h : Refines m) (b : m.B) (l : m.L)
    (hp : ¬ Fits (m.rdP (m.lOwner l)) ∨ ¬ Fits (m.rdP (m.lFee l))) :
    ∃ e, m.apply_live_close_full_bucket_plan b l = fail e := by
  by_cases ho : Fits (m.rdP (m.lOwner l))
  · obtain ⟨o, ho', -⟩ := h.ring _ _ ho
    obtain ⟨e, he⟩ := h.ring_panics (m.fee b) (m.lFee l) (hp.resolve_left (not_not_intro ho))
    exact ⟨e, h.close_full_fails b l e (.inr ⟨o, ho', he⟩)⟩
  · obtain ⟨e, he⟩ := h.ring_panics (m.owner b) (m.lOwner l) ho
    exact ⟨e, h.close_full_fails b l e (.inl he)⟩

/-- A decrease whose two ring plans fit returns, refused with `InvalidArgument` (`2^32`) where
    `RealSpec.CloseExit.remaining` refuses; otherwise it writes the plan's free atoms, the
    allocated atoms `remaining` keeps, one open unsettled position, the plan's revision and the
    two rings `applyPlan` gives, and no other field. -/
theorem decrease_answer (h : Refines m) (b : m.B) (p : m.P) (q : Std.U64) (l : m.L)
    (ho : Fits (m.rdP (m.lOwner l))) (hf : Fits (m.rdP (m.lFee l))) :
    ∃ r, m.apply_live_decrease_bucket_plan b p q l = ok r ∧
      (RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val = none →
        ∃ e, r = .Err e ∧ m.code e = 2 ^ 32) ∧
      (∀ v, RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val =
          some v →
        ∃ nb, r = .Ok nb ∧ m.free nb = m.lFree l ∧ (m.allocated nb).val = v ∧
          (m.unsettled nb).val = 1 ∧ m.rev nb = m.lRev l ∧
          side (m.owner nb) = applyPlan (side (m.owner b)) (m.rdP (m.lOwner l)) ∧
          side (m.fee nb) = applyPlan (side (m.fee b)) (m.rdP (m.lFee l)) ∧
          m.keep nb = m.keep b) := by
  obtain ⟨o, ho', hso⟩ := h.ring _ _ ho
  obtain ⟨f, hf', hsf⟩ := h.ring _ _ hf
  obtain ⟨r, hr, herr, hok⟩ := h.base.decrease b p q l o f ho' hf'
  refine ⟨r, hr, herr, fun v hv => ?_⟩
  obtain ⟨nb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok v hv
  exact ⟨nb, h1, h2, h3, h4, h5, h6 ▸ hso, h7 ▸ hsf, h8⟩

/-- A decrease by zero, or by at least the position's absolute size, is refused with
    `InvalidArgument` (`2^32`), whatever the ring plans. -/
theorem decrease_refused (h : Refines m) (b : m.B) (p : m.P) (q : Std.U64) (l : m.L)
    (hq : q.val = 0 ∨ (m.size p).val.natAbs ≤ q.val) :
    ∃ e, m.apply_live_decrease_bucket_plan b p q l = ok (.Err e) ∧ m.code e = 2 ^ 32 :=
  h.decrease_none b p q l ((RealSpec.CloseExit.remaining_none_iff _ _ _).mpr hq)

/-- After a decrease whose two ring plans fit, the bucket's allocated atoms are at most the
    position's allocated atoms, and the bucket has one open unsettled position. -/
theorem decrease_allocated_le (h : Refines m) {b : m.B} {p : m.P} {q : Std.U64} {l : m.L}
    (ho : Fits (m.rdP (m.lOwner l))) (hf : Fits (m.rdP (m.lFee l))) {nb : m.B}
    (hx : m.apply_live_decrease_bucket_plan b p q l = ok (.Ok nb)) :
    (m.allocated nb).val ≤ (m.pAllocated p).val ∧ (m.unsettled nb).val = 1 ∧
      m.keep nb = m.keep b := by
  obtain ⟨o, ho', -⟩ := h.ring _ _ ho
  obtain ⟨f, hf', -⟩ := h.ring _ _ hf
  exact Headline.BucketApply.decrease_allocated_le h.base ho' hf' hx

/-- A decrease that `RealSpec.CloseExit.remaining` accepts, with an owner or fee ring plan that
    does not fit, panics. -/
theorem decrease_panics (h : Refines m) (b : m.B) (p : m.P) (q : Std.U64) (l : m.L) {v : Nat}
    (hv : RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val = some v)
    (hp : ¬ Fits (m.rdP (m.lOwner l)) ∨ ¬ Fits (m.rdP (m.lFee l))) :
    ∃ e, m.apply_live_decrease_bucket_plan b p q l = fail e := by
  by_cases ho : Fits (m.rdP (m.lOwner l))
  · obtain ⟨o, ho', -⟩ := h.ring _ _ ho
    obtain ⟨e, he⟩ := h.ring_panics (m.fee b) (m.lFee l) (hp.resolve_left (not_not_intro ho))
    exact ⟨e, h.decrease_fails b p q l v e hv (.inr ⟨o, ho', he⟩)⟩
  · obtain ⟨e, he⟩ := h.ring_panics (m.owner b) (m.lOwner l) ho
    exact ⟨e, h.decrease_fails b p q l v e hv (.inl he)⟩

/-- A terminal finalize whose two ring plans fit keeps the bucket's free and allocated atoms and
    open unsettled count, and writes the plan's revision and the two rings `applyPlan` gives, and
    no other field. -/
theorem finalize_answer (h : Refines m) (b : m.B) (t : m.T) (ho : Fits (m.rdP (m.tOwner t)))
    (hf : Fits (m.rdP (m.tFee t))) :
    ∃ nb, m.apply_terminal_finalize_bucket_plan_vnext b t = ok nb ∧ m.free nb = m.free b ∧
      m.allocated nb = m.allocated b ∧ m.unsettled nb = m.unsettled b ∧ m.rev nb = m.tRev t ∧
      side (m.owner nb) = applyPlan (side (m.owner b)) (m.rdP (m.tOwner t)) ∧
      side (m.fee nb) = applyPlan (side (m.fee b)) (m.rdP (m.tFee t)) ∧ m.keep nb = m.keep b := by
  obtain ⟨o, ho', hso⟩ := h.ring _ _ ho
  obtain ⟨f, hf', hsf⟩ := h.ring _ _ hf
  obtain ⟨nb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.base.finalize b t o f ho' hf'
  exact ⟨nb, h1, h2, h3, h4, h5, h6 ▸ hso, h7 ▸ hsf, h8⟩

/-- A terminal finalize whose owner or fee ring plan does not fit panics. -/
theorem finalize_panics (h : Refines m) (b : m.B) (t : m.T)
    (hp : ¬ Fits (m.rdP (m.tOwner t)) ∨ ¬ Fits (m.rdP (m.tFee t))) :
    ∃ e, m.apply_terminal_finalize_bucket_plan_vnext b t = fail e := by
  by_cases ho : Fits (m.rdP (m.tOwner t))
  · obtain ⟨o, ho', -⟩ := h.ring _ _ ho
    obtain ⟨e, he⟩ := h.ring_panics (m.fee b) (m.tFee t) (hp.resolve_left (not_not_intro ho))
    exact ⟨e, h.finalize_fails b t e (.inr ⟨o, ho', he⟩)⟩
  · obtain ⟨e, he⟩ := h.ring_panics (m.owner b) (m.tOwner t) ho
    exact ⟨e, h.finalize_fails b t e (.inl he)⟩

/-- On every margin, the terminal entry answers as `enterTerminal`, with the encoder's answer on
    the settled margin. -/
theorem enter_answer (h : Refines m) (g : m.M) :
    Interface.Refines m.code (m.candidate_enter_terminal_margin_vnext g) (fun c => (m.mrev c).val)
      (enterTerminal (m.status g).canSettle (m.mrev g).val
        (Interface.SettlerExpiry.encAnswer m.code (m.encode (m.settled g)))) :=
  h.base.enter g h.encode

/-- A market enters its terminal state only from `Active`, `CloseOnly` or `SafetyOnly`; the margin
    after it is `Settled`, with the revision plus one, and every other field of the margin. -/
theorem enter_settles (h : Refines m) {g c : m.M}
    (hx : m.candidate_enter_terminal_margin_vnext g = ok (.Ok c)) :
    (m.status g).canSettle = true ∧ m.status c = .Settled ∧
      (m.mrev c).val = (m.mrev g).val + 1 ∧ m.keepM c = m.keepM g :=
  Headline.BucketApply.enter_settles h.base h.encode hx

/-- From any other lifecycle, the entry is refused with `OperationSequenceMismatch` (75). -/
theorem enter_refused (h : Refines m) {g : m.M} (hn : (m.status g).canSettle = false) :
    ∃ e, m.candidate_enter_terminal_margin_vnext g = ok (.Err e) ∧ m.code e = SEQUENCE :=
  Headline.BucketApply.enter_refused h.base h.encode hn

end Headline.BucketRing
