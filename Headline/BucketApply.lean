/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.BucketApply
public import Spec.CloseExit

/-!
# Headline theorems on the extracted exit steps of `Interface.BucketApply`

Headline theorems on the extracted exit steps of `Interface.BucketApply`, from the specification
of `Spec/BucketApply.lean`.

Rust source: `accounting/close.rs`, `accounting/terminal.rs` and `secure.rs` under
`programs/engine/src` at commit d8a4d29f, as `Interface.BucketApply` gives it.

The theorems take the `Refines` statements of `Interface.BucketApply` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.deprecated false

namespace Headline.BucketApply
open Interface.BucketApply RealSpec.BucketApply

variable {m : Model}

/-- After a full close, the trader bucket holds no allocated atom and no open unsettled position;
    its free atoms and revision are the plan's, and nothing else but the two rings changes. -/
theorem close_full_clears (h : Refines m) {b : m.B} {l : m.L} {o f : Ring}
    (ho : m.ring (m.owner b) (m.lOwner l) = ok o) (hf : m.ring (m.fee b) (m.lFee l) = ok f) :
    ∃ nb, m.apply_live_close_full_bucket_plan b l = ok nb ∧ (m.allocated nb).val = 0 ∧
      (m.unsettled nb).val = 0 ∧ m.free nb = m.lFree l ∧ m.keep nb = m.keep b := by
  obtain ⟨nb, h1, h2, h3, h4, -, -, -, h8⟩ := h.close_full b l o f ho hf
  exact ⟨nb, h1, h3, h4, h2, h8⟩

/-- After a decrease, the bucket's allocated atoms are at most the position's allocated atoms, and
    the bucket has one open unsettled position; no other field but the rings, the free atoms and
    the revision changes. -/
theorem decrease_allocated_le (h : Refines m) {b : m.B} {p : m.P} {q : Std.U64} {l : m.L}
    {o f : Ring} (ho : m.ring (m.owner b) (m.lOwner l) = ok o)
    (hf : m.ring (m.fee b) (m.lFee l) = ok f) {nb : m.B}
    (hx : m.apply_live_decrease_bucket_plan b p q l = ok (.Ok nb)) :
    (m.allocated nb).val ≤ (m.pAllocated p).val ∧ (m.unsettled nb).val = 1 ∧
      m.keep nb = m.keep b := by
  obtain ⟨r, hr, herr, hok⟩ := h.decrease b p q l o f ho hf
  rw [hx] at hr
  have hr' := (Result.ok_injective hr).symm
  cases hs : RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val with
  | none =>
    obtain ⟨e, he, -⟩ := herr hs
    rw [hr'] at he; cases he
  | some v =>
    obtain ⟨nb', hnb, -, h3, h4, -, -, -, h8⟩ := hok v hs
    rw [hr'] at hnb
    cases hnb
    exact ⟨h3 ▸ (RealSpec.CloseExit.remaining_ceil hs).2.2, h4, h8⟩

/-- A decrease by zero, or by at least the position's absolute size, is refused with
    `InvalidArgument` (`2^32`). -/
theorem decrease_refused (h : Refines m) {b : m.B} {p : m.P} {q : Std.U64} {l : m.L}
    {o f : Ring} (ho : m.ring (m.owner b) (m.lOwner l) = ok o)
    (hf : m.ring (m.fee b) (m.lFee l) = ok f)
    (hq : q.val = 0 ∨ (m.size p).val.natAbs ≤ q.val) :
    ∃ e, m.apply_live_decrease_bucket_plan b p q l = ok (.Err e) ∧ m.code e = 2 ^ 32 := by
  obtain ⟨r, hr, herr, -⟩ := h.decrease b p q l o f ho hf
  obtain ⟨e, he, hc⟩ := herr ((RealSpec.CloseExit.remaining_none_iff _ _ _).mpr hq)
  subst he
  exact ⟨e, hr, hc⟩

/-- A terminal finalize changes neither the bucket's free nor its allocated atoms nor its open
    unsettled count: only the two rings and the revision. -/
theorem finalize_keeps_balances (h : Refines m) {b : m.B} {t : m.T} {o f : Ring}
    (ho : m.ring (m.owner b) (m.tOwner t) = ok o) (hf : m.ring (m.fee b) (m.tFee t) = ok f) :
    ∃ nb, m.apply_terminal_finalize_bucket_plan_vnext b t = ok nb ∧ m.free nb = m.free b ∧
      m.allocated nb = m.allocated b ∧ m.unsettled nb = m.unsettled b ∧ m.keep nb = m.keep b := by
  obtain ⟨nb, h1, h2, h3, h4, -, -, -, h8⟩ := h.finalize b t o f ho hf
  exact ⟨nb, h1, h2, h3, h4, h8⟩

/-- When the margin encoder returns: a market enters its terminal state only from `Active`,
    `CloseOnly` or `SafetyOnly`; the margin after it is `Settled`, with the revision plus one, and
    every other field of the margin. -/
theorem enter_settles (h : Refines m) (hE : ∀ x, ∃ r, m.encode x = ok r) {g c : m.M}
    (hx : m.candidate_enter_terminal_margin_vnext g = ok (.Ok c)) :
    (m.status g).canSettle = true ∧ m.status c = .Settled ∧
      (m.mrev c).val = (m.mrev g).val + 1 ∧ m.keepM c = m.keepM g := by
  have hs := (h.enter g hE).ok_spec hx
  obtain ⟨h1, -, h3, -⟩ := enterTerminal_ok hs
  have hc := h.enter_settled g c hE hx
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [hc]; exact h.settled_status g
  · rw [hc]; exact h.settled_keeps g

/-- From any other lifecycle, the entry is refused with `OperationSequenceMismatch` (75). -/
theorem enter_refused (h : Refines m) (hE : ∀ x, ∃ r, m.encode x = ok r) {g : m.M}
    (hn : (m.status g).canSettle = false) :
    ∃ e, m.candidate_enter_terminal_margin_vnext g = ok (.Err e) ∧ m.code e = SEQUENCE := by
  have hs := h.enter g hE
  rw [hn, enterTerminal_closed] at hs
  exact hs.spec_err rfl

end Headline.BucketApply
