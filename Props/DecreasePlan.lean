/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.DecreasePlanM
public import Props.Decrease

/-!
# Properties of the decrease plan specification `Spec/DecreasePlanM.lean`

Properties of the decrease plan specification `Spec/DecreasePlanM.lean`: the split of the
allocation between the remaining allocation and the released share, what a returned answer is,
and the refusal of the reduction. Integers, no extracted code.

Rust source: `accounting/close.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.DecreasePlanM` gives it.

Proven on the specification only; `Headline.DecreasePlan` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.DecreasePlanM
open RealSpec.DecreaseM

/-- A remaining allocation: the reduction is above 0 and below the absolute size, and the
    remaining allocation is the allocation less `⌊allocated · reduce / |size|⌋`. -/
theorem remaining_ok {a : Nat} {size : Int} {reduce r : Nat}
    (h : remaining a size reduce = .ok r) :
    0 < reduce ∧ reduce < size.natAbs ∧ r = a - a * reduce / size.natAbs := by
  unfold remaining at h
  by_cases hc : reduce = 0 ∨ size.natAbs ≤ reduce
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; cases h
    exact ⟨by omega, by omega, rfl⟩

/-- The split of the allocation by a decrease: the remaining allocation and the released share
    `⌊allocated · reduce / |size|⌋` add up to the allocation; the released share times the
    absolute size is at most the allocation times the reduction, and less than the absolute size
    above it (the pro-rata share rounded down); the remaining allocation is at least the pro-rata
    share of the remaining size; and a position with an allocation keeps part of it. -/
theorem remaining_split {a : Nat} {size : Int} {reduce r : Nat}
    (h : remaining a size reduce = .ok r) :
    r + a * reduce / size.natAbs = a ∧
      (a - r) * size.natAbs ≤ a * reduce ∧ a * reduce < (a - r + 1) * size.natAbs ∧
      a * (size.natAbs - reduce) ≤ r * size.natAbs ∧ (0 < a → 0 < r) := by
  obtain ⟨h0, hl, hr⟩ := remaining_ok h
  subst hr
  generalize size.natAbs = S at *
  have hS : 0 < S := by omega
  have hq1 : a * reduce / S * S ≤ a * reduce := Nat.div_mul_le_self _ _
  have hdm := Nat.div_add_mod (a * reduce) S
  have hmod := Nat.mod_lt (a * reduce) hS
  have e1 : a * S = a * reduce + a * (S - reduce) := by
    rw [← Nat.mul_add]; congr 1; omega
  have e2 : a * 1 ≤ a * (S - reduce) := Nat.mul_le_mul_left a (by omega)
  rw [Nat.mul_one] at e2
  have hqa : a * reduce / S ≤ a := Nat.div_le_of_le_mul (by rw [Nat.mul_comm S a]; omega)
  have hlt : 0 < a → a * reduce / S < a := fun ha =>
    (Nat.div_lt_iff_lt_mul hS).2 (by omega)
  generalize a * reduce / S = q at *
  have hsm : (a - q) * S = a * S - q * S := Nat.sub_mul a q S
  have hqS : q * S ≤ a * S := Nat.mul_le_mul_right S hqa
  have hsucc : (q + 1) * S = q * S + S := by rw [Nat.add_mul, Nat.one_mul]
  have hcomm : S * q = q * S := Nat.mul_comm S q
  have hd : a - (a - q) = q := by omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact hq1
  · rw [hd, hsucc]; omega
  · rw [hsm]; omega
  · intro ha; have := hlt ha; omega

/-- A returned answer: the remaining allocation and the decrease with it, each returned. -/
theorem plan_ok {a : Nat} {p : Pos} {reduce : Nat} {n : Next} {r : Nat}
    (h : plan a p reduce = .ok (n, r)) :
    remaining a p.size reduce = .ok r ∧ decrease p reduce = .ok n := by
  unfold plan at h
  cases hr : remaining a p.size reduce with
  | error c => rw [hr] at h; cases h
  | ok r' =>
    rw [hr] at h; dsimp only at h
    cases hd : decrease p reduce with
    | error c => rw [hd] at h; cases h
    | ok n' => rw [hd] at h; cases h; exact ⟨rfl, rfl⟩

/-- A reduction of 0 or of at least the absolute size is refused with `InvalidArgument`, before
    any check of the position. -/
theorem plan_refuses_reduction {a : Nat} {p : Pos} {reduce : Nat}
    (h : reduce = 0 ∨ p.size.natAbs ≤ reduce) : plan a p reduce = .error INVALID_ARGUMENT := by
  unfold plan remaining; rw [ite_eq_left h]

end RealSpec.DecreasePlanM
