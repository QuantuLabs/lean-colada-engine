/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CloseExit

/-!
# Headline theorems on `decrease_remaining_allocated_atoms` and `degraded_close_price`

Headline theorems on the extracted `decrease_remaining_allocated_atoms` and
`degraded_close_price`, from `Interface.CloseExit` and the specification of
`Spec/CloseExit.lean`.

Rust source: `accounting/close.rs` and `secure.rs` under `programs/engine/src` at commit d8a4d29f,
as `Interface.CloseExit` gives it.

The theorems take the `Refines` statements of `Interface.CloseExit` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CloseExit
open Interface.CloseExit RealSpec.CloseExit

variable {m : Model}

/-- An `Except` whose `mapError` is `.ok w` is `.ok w`. -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {w : α}
    (h : x.mapError f = .ok w) : x = .ok w := by
  cases x with
  | error e => cases h
  | ok v => cases h; rfl

/-- After a partial close by `r` of a position of absolute size `s`, the allocation kept is the
    remaining proportion `allocated · (s − r) / s` rounded up, and at most the allocation: the
    released slice is rounded down. -/
theorem decrease_keeps_ceil (h : Refines m) {p : m.Pos} {r v : Std.U64}
    (hx : m.decrease_remaining_allocated_atoms p r = ok (.Ok v)) :
    (m.allocated p).val * ((m.size p).val.natAbs - r.val) ≤ v.val * (m.size p).val.natAbs ∧
    v.val * (m.size p).val.natAbs <
      (m.allocated p).val * ((m.size p).val.natAbs - r.val) + (m.size p).val.natAbs ∧
    v.val ≤ (m.allocated p).val := by
  have hs := (h.decrease p r).ok_spec hx
  cases hr : remaining (m.allocated p).val (m.size p).val.natAbs r.val with
  | none => rw [hr] at hs; cases hs
  | some w =>
    rw [hr] at hs
    have hw : w = v.val := Except.ok.inj hs
    subst hw
    exact remaining_ceil hr

/-- A partial close by zero, or by at least the position's absolute size, is refused with
    `InvalidArgument`; any other reduction answers. -/
theorem decrease_refused_iff (h : Refines m) (p : m.Pos) (r : Std.U64) :
    ((r.val = 0 ∨ (m.size p).val.natAbs ≤ r.val) →
      ∃ e, m.decrease_remaining_allocated_atoms p r = ok (.Err e) ∧ m.code e = 2 ^ 32) ∧
    (¬ (r.val = 0 ∨ (m.size p).val.natAbs ≤ r.val) →
      ∃ v, m.decrease_remaining_allocated_atoms p r = ok (.Ok v)) := by
  refine ⟨fun hr => (h.decrease p r).spec_err ?_, fun hr => ?_⟩
  · rw [(remaining_none_iff _ _ _).mpr hr]; rfl
  · cases hq : remaining (m.allocated p).val (m.size p).val.natAbs r.val with
    | none => exact absurd ((remaining_none_iff _ _ _).mp hq) hr
    | some w =>
      obtain ⟨v, hv, -⟩ := (h.decrease p r).spec_ok (w := w) (by rw [hq]; rfl)
      exact ⟨v, hv⟩

/-- A degraded close without a reference that answers `(e, b')`: the execution is not 0 and the
    bound answered is at least the execution and the bound passed in; a buy executes at no less
    than the quote, no less than the carried upper bound times the ceiling multiplier, rounded up
    (unless that passes `2^64 − 1`), and at most the limit; a sell at no more than the quote, no
    more than the carried lower bound times the floor multiplier, rounded down (when that is at
    least 1), and at least the limit. -/
theorem degraded_no_reference_facts (h : Refines m) {q b lim : Std.U64}
    {c : Array Std.U64 3#usize} {lo pt up : Std.U64} (hc : c.val = [lo, pt, up]) {buy rec : Bool}
    {e b' : Std.U64} (hx : m.degraded_close_price q b c none buy lim rec = ok (.Ok (e, b'))) :
    0 < e.val ∧ e.val ≤ b'.val ∧ b.val ≤ b'.val ∧
    (buy = true → q.val ≤ e.val ∧
      (up.val * ceilBps rec ≤ U64_MAX * 10000 → up.val * ceilBps rec ≤ e.val * 10000) ∧
      e.val ≤ lim.val) ∧
    (buy = false → e.val ≤ q.val ∧
      (10000 ≤ lo.val * floorBps rec → e.val * 10000 ≤ lo.val * floorBps rec) ∧
      lim.val ≤ e.val) :=
  price_facts (mapError_ok ((h.degraded_no_reference q b c lo pt up buy lim rec hc).ok_spec hx))

/-- A degraded close with a reference, when the secure fill answers `f`, that answers `(e, b')`:
    the same as without a reference, with the fill `f` in place of the quote. -/
theorem degraded_fill_facts (h : Refines m) {q b lim : Std.U64} {c : Array Std.U64 3#usize}
    {lo pt up : Std.U64} (hc : c.val = [lo, pt, up]) {ref : Std.U128} {buy rec : Bool}
    {f : Std.U64} (hf : m.secure_fill q pt ref buy = ok (.Ok f)) {e b' : Std.U64}
    (hx : m.degraded_close_price q b c (some ref) buy lim rec = ok (.Ok (e, b'))) :
    0 < e.val ∧ e.val ≤ b'.val ∧ b.val ≤ b'.val ∧
    (buy = true → f.val ≤ e.val ∧
      (up.val * ceilBps rec ≤ U64_MAX * 10000 → up.val * ceilBps rec ≤ e.val * 10000) ∧
      e.val ≤ lim.val) ∧
    (buy = false → e.val ≤ f.val ∧
      (10000 ≤ lo.val * floorBps rec → e.val * 10000 ≤ lo.val * floorBps rec) ∧
      lim.val ≤ e.val) :=
  price_facts (mapError_ok ((h.degraded_fill q b c lo pt up ref buy lim rec f hc hf).ok_spec hx))

/-- A degraded close with a reference whose secure fill refuses is refused with `Overflow` (12). -/
theorem degraded_fill_refused (h : Refines m) {q b lim : Std.U64} {c : Array Std.U64 3#usize}
    {lo pt up : Std.U64} (hc : c.val = [lo, pt, up]) {ref : Std.U128} {buy rec : Bool} {er : m.ME}
    (hf : m.secure_fill q pt ref buy = ok (.Err er)) :
    ∃ x, m.degraded_close_price q b c (some ref) buy lim rec = ok (.Err x) ∧ m.code x = 12 :=
  (h.degraded_fill_refused q b c lo pt up ref buy lim rec er hc hf).spec_err rfl

end Headline.CloseExit
