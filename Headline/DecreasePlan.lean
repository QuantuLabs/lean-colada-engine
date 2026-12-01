/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.DecreasePlan
public import Props.DecreasePlan

/-!
# Headline theorems on the extracted `apply_live_decrease_position_plan`

Headline theorems on the extracted `apply_live_decrease_position_plan` (programs/engine at commit
d8a4d29f), from `Interface.DecreasePlan` and the properties in `Props/DecreasePlan.lean` and
`Props/Decrease.lean`. A returned candidate is read through the fields the decrease reads (`pos`).

Rust source: `accounting/close.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.DecreasePlan` gives it.

The theorems take the `Refines` statements of `Interface.DecreasePlan` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.DecreasePlan
open Interface.DecreasePlan RealSpec.DecreaseM RealSpec.DecreasePlanM RealSpec.PositionShape

variable {m : Model}

/-- When the candidate after its encoding and the revision check is returned, it is the candidate
    itself, and its revision is the plan's. -/
theorem planThen_ok {l : m.L} {c c' : m.P} (h : m.planThen l c' = ok (.Ok c)) :
    c = c' ∧ (m.written c').revision = m.nextRevision l := by
  unfold Model.planThen at h
  cases hx : m.encode c' with
  | ret r =>
    rw [hx, bind_tc_ok] at h
    cases r with
    | Ok v =>
      dsimp only at h
      by_cases hr : (m.written c').revision = m.nextRevision l
      · rw [ite_eq_left hr] at h; cases Result.ok_injective h; exact ⟨rfl, hr⟩
      · rw [ite_eq_right hr] at h; cases Result.ok_injective h
    | Err e => cases Result.ok_injective h
  | vis i k => rw [hx, bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [hx, bind_tc_div] at h; exact absurd h div_not_ok

/-- A candidate the function returns is the specification's answer: its written fields and its
    allocation are those of the answer, the fields the decrease does not write are those of the
    position, and its revision is the plan's. -/
theorem candidate (h : Refines m) {p : m.P} {reduce : Std.U64} {l : m.L} {c : m.P}
    (hc : m.apply_live_decrease_position_plan p reduce l = ok (.Ok c)) :
    plan (m.allocated p) (m.pos p) reduce.val = .ok (m.written c, m.allocated c) ∧
      m.rest c = m.rest p ∧ (m.written c).revision = m.nextRevision l := by
  have ha := h.plan p reduce l
  cases hs : plan (m.allocated p) (m.pos p) reduce.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hc] at he; cases Result.ok_injective he
  | ok nr =>
    obtain ⟨n, r⟩ := nr
    rw [hs] at ha
    obtain ⟨c', h1, h2, h3, h4⟩ := ha
    rw [hc] at h4
    obtain ⟨e, hrev⟩ := planThen_ok h4.symm
    subst e
    exact ⟨by rw [h1, h2], h3, hrev⟩

/-- What a decrease releases and never exceeds: the candidate's allocation and the released share
    `⌊allocated · reduce / |size|⌋` add up to the position's allocation; the released share times
    the absolute size is at most the allocation times the reduction and less than the absolute size
    above it; the candidate keeps at least the pro-rata share of the remaining size, and part of a
    non-zero allocation. -/
theorem allocation_split (h : Refines m) {p : m.P} {reduce : Std.U64} {l : m.L} {c : m.P}
    (hc : m.apply_live_decrease_position_plan p reduce l = ok (.Ok c)) :
    m.allocated c + m.allocated p * reduce.val / (m.pos p).size.natAbs = m.allocated p ∧
      (m.allocated p - m.allocated c) * (m.pos p).size.natAbs ≤ m.allocated p * reduce.val ∧
      m.allocated p * reduce.val < (m.allocated p - m.allocated c + 1) * (m.pos p).size.natAbs ∧
      m.allocated p * ((m.pos p).size.natAbs - reduce.val) ≤
        m.allocated c * (m.pos p).size.natAbs ∧
      (0 < m.allocated p → 0 < m.allocated c) := by
  obtain ⟨hs, -, -⟩ := candidate h hc
  exact remaining_split (plan_ok hs).1

/-- The candidate is the decrease of the position by the reduction: its absolute size is the
    position's less the reduction, on the same side; the funding basis is kept at the new size;
    the entry notional is the new absolute size; and the revision is the position's plus 1, which
    is the plan's. -/
theorem candidate_is_decrease (h : Refines m) {p : m.P} {reduce : Std.U64} {l : m.L} {c : m.P}
    (hc : m.apply_live_decrease_position_plan p reduce l = ok (.Ok c)) :
    (m.pos c).size.natAbs + reduce.val = (m.pos p).size.natAbs ∧
      (m.pos c).size.sign = (m.pos p).size.sign ∧
      (m.pos c).size * (m.pos c).fundingCheckpoint + (m.pos c).fundingRemainder =
        (m.pos c).size * (m.pos p).fundingCheckpoint + (m.pos p).fundingRemainder ∧
      (m.pos c).notional = (m.pos c).size.natAbs ∧
      (m.pos c).revision = (m.pos p).revision + 1 ∧ (m.pos c).revision = m.nextRevision l := by
  obtain ⟨hs, -, hrev⟩ := candidate h hc
  have hd := (plan_ok hs).2
  obtain ⟨w1, w2, w3, w4, w5⟩ := h.written c
  rw [w1, w2, w3, w4, w5]
  obtain ⟨d1, d2, -⟩ := decrease_size hd
  obtain ⟨f1, -, -⟩ := decrease_funding hd
  exact ⟨d1, d2, f1, (decrease_notional hd).1, decrease_revision hd, hrev⟩

/-- The candidate passes the shape check. -/
theorem candidate_shaped (h : Refines m) {p : m.P} {reduce : Std.U64} {l : m.L} {c : m.P}
    (hc : m.apply_live_decrease_position_plan p reduce l = ok (.Ok c)) :
    shape (m.pos c).toPos = .ok () := by
  obtain ⟨hs, hr, -⟩ := candidate h hc
  have hd := (plan_ok hs).2
  obtain ⟨w1, w2, w3, w4, -⟩ := h.written c
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.rest c p hr
  exact decrease_shape (h.size_bound p) (h.checkpoint_bound p) hd w1 w2 w3 w4 r1 r2 r3 r4 r5

/-- A reduction of 0 or of at least the absolute size is refused with `InvalidArgument`, whatever
    the other fields of the position. -/
theorem refuses_reduction (h : Refines m) (p : m.P) (reduce : Std.U64) (l : m.L)
    (hr : reduce.val = 0 ∨ (m.pos p).size.natAbs ≤ reduce.val) :
    ∃ e, m.apply_live_decrease_position_plan p reduce l = ok (.Err e) ∧
      m.code e = INVALID_ARGUMENT := by
  have ha := h.plan p reduce l
  rw [plan_refuses_reduction hr] at ha
  exact ha

end Headline.DecreasePlan
