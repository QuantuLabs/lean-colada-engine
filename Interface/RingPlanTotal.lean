/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Headline.BucketRing
public import Interface.Stop

/-!
# The ring plan writer and the bucket appliers on every plan

`Interface.RingClaim.Refines` states `apply_trader_ring_plan` (`accounting/ring.rs:194` under
programs/engine/src, program commit 5b65de6c) on the plans that are disabled or have an issue
index below 50, and `Interface.BucketRing.Refines` states `apply_live_close_full_bucket_plan`
(`accounting/close.rs:479`) and `apply_terminal_finalize_bucket_plan_vnext`
(`accounting/terminal.rs:616`) on the buckets whose two ring plans are such plans (`Fits`). On the
other plans both state a failure without naming it. `RingStops` and `BucketStops` name it:
`arrayOutOfBounds`, the write of the issue cell outside the 50 cells of the ring. Each `…_total`
theorem states the outcome on every input.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RingPlanTotal
open Interface.Ring (Side Plan cell)
open Interface.RingClaim (applyPlan)
open Interface.BucketRing (Fits side)

/-- `applyPlan` on every plan: an enabled plan whose issue index is 50 or more stops with
    `arrayOutOfBounds`. -/
def applyPlanTotal (s : Side) (p : Plan) : Except RealSpec.Stop Side :=
  if p.enabled = true ∧ 50 ≤ p.issueIndex then .error .arrayOutOfBounds else .ok (applyPlan s p)

/-- On a plan in `Fits`, `applyPlanTotal` is `applyPlan`. -/
theorem applyPlanTotal_of_fits {s : Side} {p : Plan} (h : Fits p) :
    applyPlanTotal s p = .ok (applyPlan s p) := by
  unfold applyPlanTotal
  rw [if_neg (fun hc => Interface.BucketRing.not_fits.mpr hc h)]

/-- An enabled plan with issue index 50 stops. -/
theorem applyPlanTotal_index50 (s : Side) :
    applyPlanTotal s ⟨true, 0, 50, 0, 0, 0, 0⟩ = .error .arrayOutOfBounds := rfl

/-- The ring plan writer on an enabled plan whose issue index is 50 or more:
    `arrayOutOfBounds`. -/
structure RingStops (m : Interface.RingClaim.Model) : Prop where
  apply : ∀ ring mature cursor slot p, (m.rdP p).enabled = true → 50 ≤ (m.rdP p).issueIndex →
    m.apply_trader_ring_plan ring mature cursor slot p = fail .arrayOutOfBounds

/-- `apply_trader_ring_plan` on every input. -/
theorem apply_total {m : Interface.RingClaim.Model} (h : Interface.RingClaim.Refines m)
    (t : RingStops m) (ring : Array Std.U64 50#usize) (mature : Std.U64) (cursor : Std.U8)
    (slot : Std.U64) (p : m.P) :
    Interface.Outcome (fun r => (⟨cell r.1, r.2.1.val, r.2.2.1.val, r.2.2.2.val⟩ : Side))
      (m.apply_trader_ring_plan ring mature cursor slot p)
      (applyPlanTotal ⟨cell ring, mature.val, cursor.val, slot.val⟩ (m.rdP p)) := by
  unfold applyPlanTotal
  by_cases hc : (m.rdP p).enabled = true ∧ 50 ≤ (m.rdP p).issueIndex
  · rw [if_pos hc]
    exact t.apply ring mature cursor slot p hc.1 hc.2
  · rw [if_neg hc]
    have hf : (m.rdP p).enabled = false ∨ (m.rdP p).issueIndex < 50 := by
      cases he : (m.rdP p).enabled
      · exact .inl rfl
      · exact .inr (Nat.lt_of_not_le (fun h50 => hc ⟨he, h50⟩))
    obtain ⟨ring', mature', cursor', slot', h1, h2⟩ := h.apply ring mature cursor slot p hf
    exact ⟨_, h1, h2⟩

/-- The ring applier of the bucket steps on a plan outside `Fits`: `arrayOutOfBounds`. -/
structure BucketStops (m : Interface.BucketRing.Model) : Prop where
  ring : ∀ r p, ¬ Fits (m.rdP p) → m.ring r p = fail .arrayOutOfBounds

/-- `apply_live_close_full_bucket_plan` on every input: with its two ring plans in `Fits`, the
    answer of `Headline.BucketRing.close_full_answer`; otherwise `arrayOutOfBounds`. -/
theorem close_full_total {m : Interface.BucketRing.Model} (h : Interface.BucketRing.Refines m)
    (t : BucketStops m) (b : m.B) (l : m.L) :
    (Fits (m.rdP (m.lOwner l)) → Fits (m.rdP (m.lFee l)) →
      ∃ nb, m.apply_live_close_full_bucket_plan b l = ok nb ∧ m.free nb = m.lFree l ∧
        (m.allocated nb).val = 0 ∧ (m.unsettled nb).val = 0 ∧ m.rev nb = m.lRev l ∧
        side (m.owner nb) = applyPlan (side (m.owner b)) (m.rdP (m.lOwner l)) ∧
        side (m.fee nb) = applyPlan (side (m.fee b)) (m.rdP (m.lFee l)) ∧
        m.keep nb = m.keep b) ∧
    (¬ Fits (m.rdP (m.lOwner l)) ∨ ¬ Fits (m.rdP (m.lFee l)) →
      m.apply_live_close_full_bucket_plan b l = fail .arrayOutOfBounds) := by
  refine ⟨fun ho hf => Headline.BucketRing.close_full_answer h b l ho hf, fun hp => ?_⟩
  by_cases ho : Fits (m.rdP (m.lOwner l))
  · obtain ⟨o, ho', -⟩ := h.ring _ _ ho
    exact h.close_full_fails b l _
      (.inr ⟨o, ho', t.ring _ _ (hp.resolve_left (not_not_intro ho))⟩)
  · exact h.close_full_fails b l _ (.inl (t.ring _ _ ho))

/-- `apply_terminal_finalize_bucket_plan_vnext` on every input: with its two ring plans in
    `Fits`, the answer of `Headline.BucketRing.finalize_answer`; otherwise `arrayOutOfBounds`. -/
theorem finalize_total {m : Interface.BucketRing.Model} (h : Interface.BucketRing.Refines m)
    (t : BucketStops m) (b : m.B) (x : m.T) :
    (Fits (m.rdP (m.tOwner x)) → Fits (m.rdP (m.tFee x)) →
      ∃ nb, m.apply_terminal_finalize_bucket_plan_vnext b x = ok nb ∧ m.free nb = m.free b ∧
        m.allocated nb = m.allocated b ∧ m.unsettled nb = m.unsettled b ∧ m.rev nb = m.tRev x ∧
        side (m.owner nb) = applyPlan (side (m.owner b)) (m.rdP (m.tOwner x)) ∧
        side (m.fee nb) = applyPlan (side (m.fee b)) (m.rdP (m.tFee x)) ∧
        m.keep nb = m.keep b) ∧
    (¬ Fits (m.rdP (m.tOwner x)) ∨ ¬ Fits (m.rdP (m.tFee x)) →
      m.apply_terminal_finalize_bucket_plan_vnext b x = fail .arrayOutOfBounds) := by
  refine ⟨fun ho hf => Headline.BucketRing.finalize_answer h b x ho hf, fun hp => ?_⟩
  by_cases ho : Fits (m.rdP (m.tOwner x))
  · obtain ⟨o, ho', -⟩ := h.ring _ _ ho
    exact h.finalize_fails b x _
      (.inr ⟨o, ho', t.ring _ _ (hp.resolve_left (not_not_intro ho))⟩)
  · exact h.finalize_fails b x _ (.inl (t.ring _ _ ho))

end Interface.RingPlanTotal
