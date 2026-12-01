/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.IncreaseAt

/-!
# The Increase position with the premium's merged entry price

`candidate_increase_position_at` (`programs/engine/src/accounting/position.rs:305`, program commit
5b65de6c) takes a merged entry price `merged`: with 0 it computes `increase_entry_price` at the
execution price itself, otherwise it writes `merged`. The wrapper passes the entry price that the
premium's closure computed with `increase_entry_price` at the point price, or 0 when the premium
was not priced on the booked base (`programs/colada-wrapper/src/instructions/collateral_vnext.rs`
:3401-3429 and :3455-3462). On the specification `RealSpec.IncreaseAt.increaseAt`:

* `entryAt_merged`, `increaseAt_merged`: when `merged` is the answer of `increase_entry_price` on
  the position's absolute size and entry price, the absolute added size, their sum, the
  execution price and the side, the candidate is the one with 0, on every input, an answer or a
  refusal; so the position written by an Increase whose premium was priced is the one the same
  Increase writes when it was not, and the live liability candidate built from it by
  `candidate_resize_live_liability`, which takes no premium, is the same.
* `increase_at_merged_answer`: on any model that refines `Interface.IncreaseAt` with the three
  `U256` operations exact, `candidate_increase_position_at` called with the merged entry price
  that the model's `increase_entry_price` returns on those arguments answers the specification
  at 0, as the call at 0 does.

Not established here, read from the wrapper: that the execution price is the point price the
closure used (without a secure reference `secure_step` answers none and the execution price is
the point price, :3253-3278 and :4152-4160; with one the premium is not priced, :3393-3395); that
the closure reads the position's size and entry price at bytes 160 and 168 of the position it
increases.
-/

@[expose] public section

namespace Headline.CrowdPremiumPosition
open RealSpec.IncreaseAt RealSpec.IncreaseM
open RealSpec.PositionShape (shape I64_MIN)

/-- The entry price of the Increase at a merged entry price that `increase_entry_price` answered
    on the same arguments is the entry price at 0. -/
theorem entryAt_merged {p : Pos} {delta : Int} {price merged : Nat}
    (hm : entryPrice p.size.natAbs p.entryPrice delta.natAbs (p.size + delta).natAbs price
      (side delta) = .ok merged) :
    entryAt p delta price merged = entryAt p delta price 0 := by
  have hpos := (entryPrice_ok hm).2.1
  unfold entryAt
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hpos), ite_eq_left rfl, hm]

/-- Same-side sizes: the absolute value of the sum is the sum of the absolute values. -/
theorem natAbs_add_side {a b : Int} (h : side a = side b) :
    (a + b).natAbs = a.natAbs + b.natAbs := by
  unfold side at h
  by_cases h0 : 0 < b
  · have ha : 0 < a := by
      rw [decide_eq_true h0] at h
      exact of_decide_eq_true h
    omega
  · have ha : ¬ 0 < a := by
      rw [decide_eq_false h0] at h
      exact of_decide_eq_false h
    omega

/-- `candidate_increase_position_at`'s specification with the merged entry price `merged` that
    `increase_entry_price` answers on the absolute size, the entry price, the absolute added size,
    their sum, the execution price and the side, as the wrapper's closure computes it: the same
    answer as with 0, on every input. -/
theorem increaseAt_merged {p : Pos} {delta : Int} {price : Nat} {index : Int}
    {added merged : Nat}
    (hm : entryPrice p.size.natAbs p.entryPrice delta.natAbs (p.size.natAbs + delta.natAbs) price
      (side delta) = .ok merged) :
    increaseAt p delta price index added merged = increaseAt p delta price index added 0 := by
  unfold increaseAt
  cases shape p.toPos with
  | error c => rfl
  | ok u =>
    cases u
    dsimp only
    by_cases hc : delta = 0 ∨ delta = I64_MIN ∨ price = 0 ∨ side p.size ≠ side delta
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      have hside : side p.size = side delta :=
        Decidable.byContradiction fun h => hc (Or.inr (Or.inr (Or.inr h)))
      rw [entryAt_merged (by rw [natAbs_add_side hside]; exact hm)]

/-! ## Concrete inputs -/

/-- A long position of 100 at the entry price `2^32` with nothing else. -/
def longPos : Pos := ⟨⟨true, 100, 2 ^ 32, 100, 0, 0, 0, 0, 100⟩, 0, 0⟩

/-- The hypothesis of `increaseAt_merged` holds on an Increase of 100 at `2^32`: the merged
    entry price is `2^32`; the candidates with it and with 0 are both accepted, with that entry
    price. -/
theorem increaseAt_merged_witness :
    (entryPrice 100 (2 ^ 32) 100 (100 + 100) (2 ^ 32) true).toOption = some (2 ^ 32) ∧
      (increaseAt longPos 100 (2 ^ 32) 0 0 (2 ^ 32)).toOption.map (fun n => n.entryPrice) =
        some (2 ^ 32) ∧
      (increaseAt longPos 100 (2 ^ 32) 0 0 0).toOption.map (fun n => n.entryPrice) =
        some (2 ^ 32) := by
  decide +kernel

/-- A negative control: a merged entry price that `increase_entry_price` did not answer is
    written as it is, and the candidate differs from the one at 0. -/
theorem increaseAt_other_merged :
    (increaseAt longPos 100 (2 ^ 32) 0 0 7).toOption.map (fun n => n.entryPrice) = some 7 := by
  decide +kernel

/-! ## On a model of the two functions -/

section Extracted
open Aeneas Aeneas.Std Result Interface.IncreaseAt

/-- `candidate_increase_position_at` on any model that refines `Interface.IncreaseAt` with the
    three `U256` operations exact: called with the merged entry price `merged` that the model's
    `increase_entry_price` returns on the position's absolute size and entry price, the absolute
    added size, their sum, the price and the side, as the wrapper's closure calls it, it answers
    the specification at 0, and so does the call at 0. The hypotheses hold on the specification
    for an Increase of 100 at `2^32` (`increaseAt_merged_witness`). -/
theorem increase_at_merged_answer {m : Model} (h : RefinesExact m) (p : m.P) (delta : Std.I64)
    (price : Std.U64) (index : Std.I128) (added : Std.U64) {old entry dn next merged : Std.U64}
    {buy : Bool} (hold : old.val = (m.pos p).size.natAbs)
    (hentry : entry.val = (m.pos p).entryPrice) (hdn : dn.val = delta.val.natAbs)
    (hnext : next.val = old.val + dn.val) (hbuy : buy = side delta.val)
    (he : m.increase_entry_price old entry dn next price buy = ok (.Ok merged)) :
    m.atZero.Answer p (m.candidate_increase_position_at p delta price index added merged)
        (increaseAt (m.pos p) delta.val price.val index.val added.val 0) ∧
      m.atZero.Answer p (m.candidate_increase_position_at p delta price index added 0#u64)
        (increaseAt (m.pos p) delta.val price.val index.val added.val 0) := by
  have ha := h.base.entry h.exact old entry dn next price buy
  have hs : entryPrice old.val entry.val dn.val next.val price.val buy = .ok merged.val := by
    cases hs : entryPrice old.val entry.val dn.val next.val price.val buy with
    | error k =>
      rw [hs] at ha
      obtain ⟨e, he', -⟩ := ha
      rw [he] at he'
      cases Result.ok_injective he'
    | ok w =>
      rw [hs] at ha
      obtain ⟨w', hw, he'⟩ := ha
      rw [he] at he'
      have hv : merged = w' := by
        have hvw := Result.ok_injective he'
        cases hvw
        rfl
      rw [hv, hw]
  rw [hnext, hold, hentry, hdn, hbuy] at hs
  constructor
  · rw [← increaseAt_merged hs]
    exact h.base.increase_at h.exact p delta price index added merged
  · exact h.base.increase_at h.exact p delta price index added 0#u64

end Extracted

end Headline.CrowdPremiumPosition
