/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.LiveLiability

/-!
# Headline theorems on the live liability of `accounting::solvency`

Headline theorems on the live liability of `accounting::solvency`, from
`Interface.LiveLiability`: the upper bound `live_upper` returns bounds the live liability (its
numerator is at most the bound times `2^64`, unless the bound saturates at `u64::MAX`); the
upper bound of an observed account without a funded loss allowance is that bound; an opened
candidate without one stays under the parent cap and bounds its own live liability without
saturating; and a removal never raises the upper bound or an aggregate of the account.

The theorems take the `Refines` statements of `Interface.LiveLiability` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.LiveLiability
open Interface.LiveLiability RealSpec.LiveLiability

variable {m : Model}

/-- `capped` without a funded loss allowance: the upper bound is at most the cap and bounds the
    numerator of the new aggregates without saturating. -/
theorem capped_none {s : Solv} {a : Agg} {side : Option Side} {price cap : Nat} {index : Int}
    {c : Cand} (hf : s.funded = none) (h : capped s a side price index cap = .ok c) :
    c.agg = a ∧ c.upper ≤ cap ∧ numerator a a.base a.entry price index ≤ c.upper * 2 ^ 64 := by
  unfold capped at h
  rw [hf] at h
  simp only at h
  split at h
  · cases h
  next u hu =>
    split at h
    · cases h
    next hc =>
      cases h
      have hb := liveUpper_bound hu
      refine ⟨rfl, ?_, ?_⟩
      · show u ≤ cap
        omega
      rcases hb.2 with hb2 | ⟨hs, -⟩
      · exact hb2
      · cases hs

/-- An opened candidate (`openLive`) on an account without a funded loss allowance: its upper
    bound is at most the parent cap and bounds the numerator of its aggregates. -/
theorem openLive_none {s : Solv} {same : Bool} {p : RealSpec.PositionShape.Pos}
    {price cap : Nat} {index : Int}
    {c : Cand} (hf : s.funded = none) (h : openLive s same p price index cap = .ok c) :
    c.upper ≤ cap ∧ numerator c.agg c.agg.base c.agg.entry price index ≤ c.upper * 2 ^ 64 := by
  unfold openLive at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  next t _ =>
    obtain ⟨ha, hu, hn⟩ := capped_none hf h
    rw [ha]
    exact ⟨hu, hn⟩

/-- `live_upper` returns a bound of at most `u64::MAX` whose product with `2^64` reaches the
    numerator of the live liability, unless it saturates at `u64::MAX`. -/
theorem live_upper_bound (hm : Refines m) (c : m.C) (pb : Std.U128) (pn price : Std.U64)
    (index : Std.I128) (sat : Bool) {v : Std.U64}
    (h : m.live_upper c pb pn price index sat = ok (.Ok v)) :
    v.val ≤ 2 ^ 64 - 1 ∧
      (numerator (m.cand c).agg pb.val pn.val price.val index.val ≤ v.val * 2 ^ 64 ∨
        (sat = true ∧ v.val = 2 ^ 64 - 1)) :=
  liveUpper_bound ((hm.live_upper c pb pn price index sat).ok_spec h)

/-- An observed account without a funded loss allowance: the candidate has the account's
    aggregates, and its upper bound is at most `u64::MAX` and bounds the numerator of the live
    liability, unless it saturates at `u64::MAX`. -/
theorem observe_upper (hm : Refines m) (s : m.S) (price : Std.U64) (index : Std.I128) {c : m.C}
    (hf : (m.solv s).funded = none) (h : m.observe s price index = ok (.Ok c)) :
    (m.cand c).agg = (m.solv s).agg ∧ (m.cand c).upper ≤ 2 ^ 64 - 1 ∧
      (numerator (m.solv s).agg (m.solv s).agg.base (m.solv s).agg.entry price.val index.val ≤
          (m.cand c).upper * 2 ^ 64 ∨ (m.cand c).upper = 2 ^ 64 - 1) := by
  obtain ⟨ha, hu⟩ := observe_ok ((hm.observe s price index).ok_spec h)
  rw [hf] at hu
  have hu' : liveUpper (m.solv s).agg (m.solv s).agg.base (m.solv s).agg.entry price.val
      index.val true = .ok (m.cand c).upper := hu
  obtain ⟨h1, h2⟩ := liveUpper_bound hu'
  refine ⟨ha, h1, ?_⟩
  rcases h2 with h2 | ⟨-, h2⟩
  · exact Or.inl h2
  · exact Or.inr h2

/-- An opened candidate on an account without a funded loss allowance: its upper bound is at most
    the parent cap and bounds the numerator of the live liability of its aggregates. -/
theorem open_upper (hm : Refines m) (s : m.S) (p : m.P) (price : Std.U64) (index : Std.I128)
    (cap : Std.U64) {c : m.C} (hf : (m.solv s).funded = none)
    (h : m.open_live s p price index cap = ok (.Ok c)) :
    (m.cand c).upper ≤ cap.val ∧
      numerator (m.cand c).agg (m.cand c).agg.base (m.cand c).agg.entry price.val index.val ≤
        (m.cand c).upper * 2 ^ 64 :=
  openLive_none hf ((hm.open_live s p price index cap).ok_spec h)

/-- A removal never raises the upper bound: when the account is observed and a position removed
    from it at the same price and funding index, the removal's floor base, entry notional,
    funding product and obligation count are at most the account's, and its upper bound at most
    the observed one. -/
theorem remove_never_raises (hm : Refines m) (s : m.S) (p : m.P) (price : Std.U64)
    (index : Std.I128) {c c' : m.C} (ho : m.observe s price index = ok (.Ok c))
    (hr : m.remove s p price index = ok (.Ok c')) :
    (m.cand c').agg.base ≤ (m.solv s).agg.base ∧ (m.cand c').agg.entry ≤ (m.solv s).agg.entry ∧
      (m.cand c').agg.funding ≤ (m.solv s).agg.funding ∧
      (m.cand c').agg.count ≤ (m.solv s).agg.count ∧ (m.cand c').upper ≤ (m.cand c).upper :=
  remove_le_observe ((hm.remove s p price index).ok_spec hr)
    ((hm.observe s price index).ok_spec ho)

end Headline.LiveLiability
