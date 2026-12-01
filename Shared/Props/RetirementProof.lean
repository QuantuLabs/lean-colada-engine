/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Spec.RetirementProof

/-!
# Properties of the hand specification of `retirement_proof::flat`

Properties of the hand specification of `retirement_proof::flat`
(`Shared/Spec/RetirementProof.lean`): what `zeroRange`, `poolSlotsZero` and `flat` say about the
bytes. Byte lists, nothing extracted.

Proven on the specification only; `Shared.Headline.RetirementProof` states them on the extracted
functions.
-/

@[expose] public section
namespace Shared.Props.RetirementProof
open Shared.Spec.RetirementProof

/-- `zeroRange data start stop` holds exactly when `start ≤ stop ≤ data.length` and the byte at
    every index of `[start, stop)` is 0. -/
theorem zeroRange_iff (data : List Nat) (start stop : Nat) :
    zeroRange data start stop = true ↔
      start ≤ stop ∧ stop ≤ data.length ∧ ∀ i, start ≤ i → i < stop → data[i]? = some 0 := by
  unfold zeroRange
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun i hi1 hi2 => ?_⟩
    have hmem : data[i]'(by omega) ∈ (data.drop start).take (stop - start) := by
      rw [List.mem_iff_getElem]
      refine ⟨i - start, by simp only [List.length_take, List.length_drop]; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hi1]
    rw [List.getElem?_eq_getElem (by omega), h3 _ hmem]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun b hb => ?_⟩
    rw [List.mem_iff_getElem] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    simp only [List.length_take, List.length_drop] at hj
    have hd := h3 (start + j) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hd
    simp only [List.getElem_take, List.getElem_drop, hd]

/-- `poolSlotsZero pool` holds exactly when the eight ranges `[392 + 24 k, 392 + 24 k + 8)`,
    `k < 8`, pass `zeroRange`. -/
theorem poolSlotsZero_iff (pool : List Nat) :
    poolSlotsZero pool = true ↔
      ∀ k, k < 8 → zeroRange pool (392 + 24 * k) (392 + 24 * k + 8) = true := by
  simp only [poolSlotsZero, List.all_eq_true, List.mem_range]

/-- `flat` holds exactly when its 30 tests hold, in the order of the Rust. -/
theorem flat_true_iff (margin solvency pool share wind creator protocol : List Nat) :
    flat margin solvency pool share wind creator protocol = true ↔
      margin.length = 256 ∧ solvency.length = 768 ∧ pool.length = 656 ∧ share.length = 240 ∧
      wind.length = 176 ∧ creator.length = 96 ∧ protocol.length = 96 ∧
      (margin[9]? = some 1 ∨ margin[9]? = some 7) ∧
      zeroRange margin 152 184 = true ∧ zeroRange margin 192 208 = true ∧
      le16 margin 241 ≤ 2500 ∧ zeroRange margin 243 256 = true ∧
      solvency[9]? = some 1 ∧ solvency[228]? = some 0 ∧
      zeroRange solvency 152 228 = true ∧ zeroRange solvency 544 600 = true ∧
      zeroRange solvency 608 616 = true ∧
      ((solvency.drop 600).take 8 ≠ d2q6s001 ∨ zeroRange solvency 608 632 = true) ∧
      pool[9]? = some 4 ∧ zeroRange pool 306 336 = true ∧ zeroRange pool 352 360 = true ∧
      zeroRange pool 616 624 = true ∧ poolSlotsZero pool = true ∧
      share[9]? = some 3 ∧ zeroRange share 216 224 = true ∧
      wind[9]? = some 5 ∧ zeroRange wind 112 128 = true ∧ zeroRange wind 144 160 = true ∧
      zeroRange creator 80 88 = true ∧ zeroRange protocol 80 88 = true := by
  simp only [flat, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

end Shared.Props.RetirementProof
