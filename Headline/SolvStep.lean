/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SolvStep

/-!
# Headline theorems on `accounting::solvency::step_side` at 006d4f53

Headline theorems on `accounting::solvency::step_side` at 006d4f53, from
`Interface.SolvStep`: the bound that `long_entry_max` keeps on the entry prices of the open longs,
which the close path reads (close.rs:168).

The theorems take the `Refines` statements of `Interface.SolvStep` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SolvStep
open Interface.SolvStep

/-- The open longs `(base, entry price)` of a market are described by the aggregates: the long
    base is the sum of their bases, each base is at least 1, and a non-zero `longEntryMax` is at
    least every entry price. -/
def Bound (s : Side) (opens : List (Nat × Nat)) : Prop :=
  s.longBase = (opens.map Prod.fst).sum ∧ (∀ o ∈ opens, 1 ≤ o.1) ∧
    (s.longEntryMax ≠ 0 → ∀ o ∈ opens, o.2 ≤ s.longEntryMax)

theorem sum_zero_nil : ∀ opens : List (Nat × Nat), (∀ o ∈ opens, 1 ≤ o.1) →
    (opens.map Prod.fst).sum = 0 → opens = []
  | [], _, _ => rfl
  | o :: os, h, hs => by
    have := h o (by simp)
    simp only [List.map_cons, List.sum_cons] at hs
    omega

/-- Opening a long keeps the bound, with the new long added. -/
theorem bound_add (s s' : Side) (opens : List (Nat × Nat)) (size : Int) (price base entry : Nat)
    (hsize : 0 < size) (hb : 1 ≤ base) (hI : Bound s opens)
    (hs : step s size price base entry true = .ok s') : Bound s' ((base, price) :: opens) := by
  obtain ⟨hsum, hpos, hmax⟩ := hI
  unfold step at hs
  rw [ite_eq_left hsize, ite_eq_left rfl] at hs
  by_cases hlt : s.longBase + base < 2 ^ 128
  · rw [ite_eq_left hlt] at hs
    cases hs
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hb
      · exact hpos o ho
    · intro hne o ho
      have h0 : ¬ s.longBase + base = 0 := by omega
      simp only [ite_eq_right h0] at hne ⊢
      by_cases hc : s.longBase = 0 ∨ s.longEntryMax ≠ 0
      · simp only [ite_eq_left hc] at hne ⊢
        rcases List.mem_cons.mp ho with rfl | ho
        · exact Nat.le_max_right _ _
        · rcases hc with hc | hc
          · rw [hsum] at hc
            rw [sum_zero_nil opens hpos hc] at ho
            simp at ho
          · exact Nat.le_trans (hmax hc o ho) (Nat.le_max_left _ _)
      · simp only [ite_eq_right hc] at hne
        exact absurd hne (fun h => hc (Or.inr h))
  · rw [ite_eq_right hlt] at hs
    cases hs

/-- Closing one of the open longs keeps the bound for the others. -/
theorem bound_remove (s s' : Side) (pre post : List (Nat × Nat)) (size : Int)
    (price base entry : Nat) (hsize : 0 < size) (hI : Bound s (pre ++ (base, price) :: post))
    (hs : step s size price base entry false = .ok s') : Bound s' (pre ++ post) := by
  obtain ⟨hsum, hpos, hmax⟩ := hI
  unfold step at hs
  rw [ite_eq_left hsize, ite_eq_right Bool.false_ne_true] at hs
  by_cases hle : base ≤ s.longBase
  · rw [ite_eq_left hle] at hs
    cases hs
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_append, List.sum_append]; omega
    · intro o ho
      exact hpos o (by rcases List.mem_append.mp ho with h | h <;> simp [h])
    · intro hne o ho
      by_cases h0 : s.longBase - base = 0
      · simp only [ite_eq_left h0] at hne; exact absurd rfl hne
      · simp only [ite_eq_right h0] at hne ⊢
        exact hmax hne o (by rcases List.mem_append.mp ho with h | h <;> simp [h])
  · rw [ite_eq_right hle] at hs
    cases hs

/-- A short step keeps the long base and the long entry bound. -/
theorem bound_short (s s' : Side) (opens : List (Nat × Nat)) (size : Int)
    (price base entry : Nat) (add : Bool) (hsize : ¬ 0 < size) (hI : Bound s opens)
    (hs : step s size price base entry add = .ok s') : Bound s' opens := by
  unfold step at hs
  rw [ite_eq_right hsize] at hs
  cases add
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    by_cases h : entry ≤ s.shortNotional
    · rw [ite_eq_left h] at hs; cases hs; exact hI
    · rw [ite_eq_right h] at hs; cases hs
  · simp only [↓reduceIte] at hs
    by_cases h : s.shortNotional + entry < 2 ^ 64
    · rw [ite_eq_left h] at hs; cases hs; exact hI
    · rw [ite_eq_right h] at hs; cases hs

variable {m : Model}

/-- An `Ok` of `step_side` on aggregates `s` is `step` of their fields. -/
theorem step_ok (h : Refines m) {s t : m.S} {p : m.P} {base : Std.U128} {entry : Std.U64}
    {add : Bool} (hr : m.step_side (some s) p base entry add = ok (.Ok (), some t)) :
    step (m.side s) (m.size p) (m.price p) base.val entry.val add = .ok (m.side t) := by
  obtain ⟨r, t', hr', hread, -⟩ := h.step_some s p base entry add
  have e := Result.ok_injective (hr.symm.trans hr')
  cases e
  rw [← hread]
  rfl

/-- Opening a long (`add`) of base at least 1 keeps the bound, with the new long added. -/
theorem open_long_keeps_bound (h : Refines m) {s t : m.S} {p : m.P} {base : Std.U128}
    {entry : Std.U64} (opens : List (Nat × Nat)) (hsize : 0 < m.size p) (hb : 1 ≤ base.val)
    (hI : Bound (m.side s) opens)
    (hr : m.step_side (some s) p base entry true = ok (.Ok (), some t)) :
    Bound (m.side t) ((base.val, m.price p) :: opens) :=
  bound_add _ _ opens _ _ _ _ hsize hb hI (step_ok h hr)

/-- Closing one of the open longs keeps the bound for the others. -/
theorem close_long_keeps_bound (h : Refines m) {s t : m.S} {p : m.P} {base : Std.U128}
    {entry : Std.U64} (pre post : List (Nat × Nat)) (hsize : 0 < m.size p)
    (hI : Bound (m.side s) (pre ++ (base.val, m.price p) :: post))
    (hr : m.step_side (some s) p base entry false = ok (.Ok (), some t)) :
    Bound (m.side t) (pre ++ post) :=
  bound_remove _ _ pre post _ _ _ _ hsize hI (step_ok h hr)

/-- A short position's step keeps the bound. -/
theorem short_keeps_bound (h : Refines m) {s t : m.S} {p : m.P} {base : Std.U128}
    {entry : Std.U64} {add : Bool} (opens : List (Nat × Nat)) (hsize : ¬ 0 < m.size p)
    (hI : Bound (m.side s) opens)
    (hr : m.step_side (some s) p base entry add = ok (.Ok (), some t)) :
    Bound (m.side t) opens :=
  bound_short _ _ opens _ _ _ _ _ hsize hI (step_ok h hr)

/-- Under the bound, a non-zero `long_entry_max` at most the closeout price puts every open long's
    entry price at most the closeout price. -/
theorem entries_below_closeout {s : Side} {opens : List (Nat × Nat)} (hI : Bound s opens)
    {closeout : Nat} (hne : s.longEntryMax ≠ 0) (hc : s.longEntryMax ≤ closeout) :
    ∀ o ∈ opens, o.2 ≤ closeout :=
  fun o ho => Nat.le_trans (hI.2.2 hne o ho) hc

end Headline.SolvStep
