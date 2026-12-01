/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RingPlanTotal

/-!
# The ring applier of the live decrease on every plan

`Interface.BucketRing.Refines` states `apply_live_decrease_bucket_plan` (`accounting/close.rs:554`
under programs/engine/src, program commit 5b65de6c): a decrease that
`RealSpec.CloseExit.remaining` refuses (a reduction of 0, or one that covers the size) is refused
with `InvalidArgument` (`2^32`) before any ring call; a decrease it accepts has the answer of
`Headline.BucketRing.decrease_answer` when its two ring plans are in `Fits`, and otherwise fails
with the error of the first ring call that fails. With `BucketStops`, which names that error
(`arrayOutOfBounds`, the write of the issue cell outside the 50 cells of the ring),
`decrease_total` states the function on every input, beside `close_full_total` and
`finalize_total` in the namespace `Interface.RingPlanTotal`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RingPlanTotal
open Interface.RingClaim (applyPlan)
open Interface.BucketRing (Fits side)

/-- `apply_live_decrease_bucket_plan` on every input: refused with `InvalidArgument` (`2^32`) when
    `RealSpec.CloseExit.remaining` refuses the decrease; otherwise, with its two ring plans in
    `Fits`, the answer of `Headline.BucketRing.decrease_answer`, and `arrayOutOfBounds` when one
    of them is outside `Fits`. -/
theorem decrease_total {m : Interface.BucketRing.Model} (h : Interface.BucketRing.Refines m)
    (t : BucketStops m) (b : m.B) (p : m.P) (q : Std.U64) (l : m.L) :
    (RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val = none →
      ∃ e, m.apply_live_decrease_bucket_plan b p q l = ok (.Err e) ∧ m.code e = 2 ^ 32) ∧
    (∀ v, RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val =
        some v → Fits (m.rdP (m.lOwner l)) → Fits (m.rdP (m.lFee l)) →
      ∃ nb, m.apply_live_decrease_bucket_plan b p q l = ok (.Ok nb) ∧ m.free nb = m.lFree l ∧
        (m.allocated nb).val = v ∧ (m.unsettled nb).val = 1 ∧ m.rev nb = m.lRev l ∧
        side (m.owner nb) = applyPlan (side (m.owner b)) (m.rdP (m.lOwner l)) ∧
        side (m.fee nb) = applyPlan (side (m.fee b)) (m.rdP (m.lFee l)) ∧
        m.keep nb = m.keep b) ∧
    (∀ v, RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val =
        some v → ¬ Fits (m.rdP (m.lOwner l)) ∨ ¬ Fits (m.rdP (m.lFee l)) →
      m.apply_live_decrease_bucket_plan b p q l = fail .arrayOutOfBounds) := by
  refine ⟨h.decrease_none b p q l, fun v hv ho hf => ?_, fun v hv hp => ?_⟩
  · obtain ⟨r, hr, -, hok⟩ := Headline.BucketRing.decrease_answer h b p q l ho hf
    obtain ⟨nb, rfl, hnb⟩ := hok v hv
    exact ⟨nb, hr, hnb⟩
  · by_cases ho : Fits (m.rdP (m.lOwner l))
    · obtain ⟨o, ho', -⟩ := h.ring _ _ ho
      exact h.decrease_fails b p q l v _ hv
        (.inr ⟨o, ho', t.ring _ _ (hp.resolve_left (not_not_intro ho))⟩)
    · exact h.decrease_fails b p q l v _ hv (.inl (t.ring _ _ ho))

/-- The hypotheses of the three parts of `decrease_total` hold on concrete inputs: a reduction of
    0 is refused; a reduction of 1 on a size of 4 keeps 75 of 100 allocated atoms; a disabled plan
    is in `Fits`, an enabled plan with issue index 50 is outside it. -/
theorem decrease_total_witness :
    RealSpec.CloseExit.remaining 100 4 0 = none ∧
      RealSpec.CloseExit.remaining 100 4 1 = some 75 ∧
      Fits ⟨false, 0, 0, 0, 0, 0, 0⟩ ∧ ¬ Fits ⟨true, 0, 50, 0, 0, 0, 0⟩ :=
  ⟨rfl, rfl, .inl rfl, Interface.BucketRing.not_fits.mpr ⟨rfl, Nat.le_refl 50⟩⟩

end Interface.RingPlanTotal
