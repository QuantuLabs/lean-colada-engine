/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Decrease
public import Props.Decrease

/-!
# Headline theorems on the extracted `candidate_decrease_position`

Headline theorems on the extracted `candidate_decrease_position` (programs/engine at commit
d8a4d29f), from `Interface.Decrease` and the properties in `Props/Decrease.lean`. A returned
candidate is read through the fields the decrease reads (`pos`).

Rust source: `accounting/position.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.Decrease` gives it.

The theorems take the `Refines` statements of `Interface.Decrease` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Decrease
open Interface.Decrease RealSpec.DecreaseM RealSpec.PositionShape

variable {m : Model}

/-- When the candidate after its encoding is returned, it is the candidate itself. -/
theorem encThen_ok {c c' : m.P} (h : m.encThen c' = ok (.Ok c)) : c = c' := by
  unfold Model.encThen at h
  cases hx : m.encode c' with
  | ret r =>
    rw [hx, bind_tc_ok] at h
    cases r with
    | Ok v => cases Result.ok_injective h; rfl
    | Err e => cases Result.ok_injective h
  | vis i k => rw [hx, bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [hx, bind_tc_div] at h; exact absurd h div_not_ok

/-- A candidate the decrease returns is the one of the specification's answer: its written fields
    are that answer, its allocation is the remaining allocation given, and the fields the decrease
    does not write are those of the position. -/
theorem candidate (h : Refines m) {p : m.P} {reduce alloc : Std.U64} {c : m.P}
    (hc : m.candidate_decrease_position p reduce alloc = ok (.Ok c)) :
    decrease (m.pos p) reduce.val = .ok (m.written c) ∧ m.allocated c = alloc.val ∧
      m.rest c = m.rest p := by
  have ha := h.decrease p reduce alloc
  cases hs : decrease (m.pos p) reduce.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hc] at he; cases Result.ok_injective he
  | ok n =>
    rw [hs] at ha
    obtain ⟨c', h1, h2, h3, h4⟩ := ha
    rw [hc] at h4
    have e := encThen_ok h4.symm
    subst e
    exact ⟨by rw [h1], h2, h3⟩

/-- A decrease moves the size by the reduction toward 0 and never reaches or crosses 0: the
    candidate's absolute size is the position's less the reduction, on the same side, and the
    reduction is above 0. -/
theorem size_moves_toward_zero (h : Refines m) {p : m.P} {reduce alloc : Std.U64} {c : m.P}
    (hc : m.candidate_decrease_position p reduce alloc = ok (.Ok c)) :
    (m.pos c).size.natAbs + reduce.val = (m.pos p).size.natAbs ∧
      (m.pos c).size.sign = (m.pos p).size.sign ∧ 0 < reduce.val := by
  obtain ⟨hs, -, -⟩ := candidate h hc
  rw [(h.written c).1]
  exact RealSpec.DecreaseM.decrease_size hs

/-- A decrease keeps the funding basis at the new size: size times checkpoint plus remainder is
    the same with the candidate's checkpoint and remainder as with the position's, and the
    candidate's remainder is at least 0 and below its absolute size. -/
theorem funding_basis_kept (h : Refines m) {p : m.P} {reduce alloc : Std.U64} {c : m.P}
    (hc : m.candidate_decrease_position p reduce alloc = ok (.Ok c)) :
    (m.pos c).size * (m.pos c).fundingCheckpoint + (m.pos c).fundingRemainder =
      (m.pos c).size * (m.pos p).fundingCheckpoint + (m.pos p).fundingRemainder ∧
    0 ≤ (m.pos c).fundingRemainder ∧ (m.pos c).fundingRemainder < (m.pos c).size.natAbs := by
  obtain ⟨hs, -, -⟩ := candidate h hc
  obtain ⟨w1, -, w3, w4, -⟩ := h.written c
  rw [w1, w3, w4]
  exact RealSpec.DecreaseM.decrease_funding hs

/-- After a decrease the entry notional is the candidate's absolute size, the position's less the
    reduction. -/
theorem notional_is_size (h : Refines m) {p : m.P} {reduce alloc : Std.U64} {c : m.P}
    (hc : m.candidate_decrease_position p reduce alloc = ok (.Ok c)) :
    (m.pos c).notional = (m.pos c).size.natAbs ∧
      (m.pos c).notional + reduce.val = (m.pos p).size.natAbs := by
  obtain ⟨hs, -, -⟩ := candidate h hc
  obtain ⟨w1, w2, -⟩ := h.written c
  rw [w1, w2]
  exact RealSpec.DecreaseM.decrease_notional hs

/-- A decrease adds 1 to the revision. -/
theorem revision_plus_one (h : Refines m) {p : m.P} {reduce alloc : Std.U64} {c : m.P}
    (hc : m.candidate_decrease_position p reduce alloc = ok (.Ok c)) :
    (m.pos c).revision = (m.pos p).revision + 1 := by
  obtain ⟨hs, -, -⟩ := candidate h hc
  rw [(h.written c).2.2.2.2]
  exact RealSpec.DecreaseM.decrease_revision hs

/-- The candidate's allocation is the remaining allocation given (the atoms the caller charges),
    and the fields the decrease does not write are those of the position. -/
theorem allocation_and_rest (h : Refines m) {p : m.P} {reduce alloc : Std.U64} {c : m.P}
    (hc : m.candidate_decrease_position p reduce alloc = ok (.Ok c)) :
    m.allocated c = alloc.val ∧ m.rest c = m.rest p :=
  (candidate h hc).2

/-- A decrease returns a candidate that the shape check accepts. -/
theorem candidate_shaped (h : Refines m) {p : m.P} {reduce alloc : Std.U64} {c : m.P}
    (hc : m.candidate_decrease_position p reduce alloc = ok (.Ok c)) :
    shape (m.pos c).toPos = .ok () := by
  obtain ⟨hs, -, hr⟩ := candidate h hc
  obtain ⟨w1, w2, w3, w4, -⟩ := h.written c
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.rest c p hr
  exact RealSpec.DecreaseM.decrease_shape (h.size_bound p) (h.checkpoint_bound p) hs w1 w2 w3 w4
    r1 r2 r3 r4 r5

/-- A position that passes the shape check, with a reduction of 0 or of at least its absolute
    size, is refused with `InvalidArgument`. -/
theorem refuses_reduction (h : Refines m) (p : m.P) (reduce alloc : Std.U64)
    (hs : shape (m.pos p).toPos = .ok ())
    (hr : reduce.val = 0 ∨ (m.pos p).size.natAbs ≤ reduce.val) :
    ∃ e, m.candidate_decrease_position p reduce alloc = ok (.Err e) ∧
      m.code e = INVALID_ARGUMENT := by
  have ha := h.decrease p reduce alloc
  rw [decrease_refuses_reduction hs hr] at ha
  exact ha

/-- A position that the shape check refuses is refused with `InvalidAccountData`. -/
theorem refuses_shape (h : Refines m) (p : m.P) (reduce alloc : Std.U64) {k : Nat}
    (hs : shape (m.pos p).toPos = .error k) :
    ∃ e, m.candidate_decrease_position p reduce alloc = ok (.Err e) ∧ m.code e = INVALID_DATA := by
  have ha := h.decrease p reduce alloc
  rw [decrease_refuses_shape hs] at ha
  exact ha

end Headline.Decrease
