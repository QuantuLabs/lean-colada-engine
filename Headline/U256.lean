/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.U256

/-!
# Headline theorems on the extracted `num::u256` functions

Headline theorems on the extracted `num::u256` functions, from `Interface.U256`.

The theorems take the `Refines` statements of `Interface.U256` as hypotheses; the extracted code and
the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.U256
open Interface.U256

variable {m : Model}

/-- `n` limbs are worth less than `2^(64 n)`. -/
theorem limbValue_lt : ∀ l : List Std.U64, limbValue l < 2 ^ (64 * l.length)
  | [] => by simp [limbValue]
  | x :: xs => by
    have hx : x.val < 2 ^ 64 := by have h := x.hBounds; simpa [UScalarTy.numBits] using h
    have ih := limbValue_lt xs
    have hm : 2 ^ 64 * (limbValue xs + 1) ≤ 2 ^ 64 * 2 ^ (64 * xs.length) :=
      Nat.mul_le_mul_left _ ih
    have hp : 2 ^ (64 * (xs.length + 1)) = 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; exact Nat.mul_comm _ _
    simp only [limbValue, List.length_cons, hp]
    omega

/-- Every `U256` is below `2^256`. -/
theorem value_lt (a : Array Std.U64 4#usize) : value a < 2 ^ 256 := by
  have h := limbValue_lt a.val
  rw [Aeneas.Std.Array.property] at h
  exact h

/-- `compare` returns `Less`, `Equal` or `Greater` exactly when the first value is below, equal
    to or above the second. -/
theorem compare_iff (h : Refines m) (a b : Array Std.U64 4#usize) :
    (m.compare a b = ok .lt ↔ value a < value b) ∧
    (m.compare a b = ok .eq ↔ value a = value b) ∧
    (m.compare a b = ok .gt ↔ value b < value a) := by
  have hc := h.compare a b
  refine ⟨⟨fun hx => ?_, fun hv => ?_⟩, ⟨fun hx => ?_, fun hv => ?_⟩, ⟨fun hx => ?_, fun hv => ?_⟩⟩
  · exact Nat.compare_eq_lt.mp (Result.ok_injective (hc.symm.trans hx))
  · rw [hc, Nat.compare_eq_lt.mpr hv]
  · exact Nat.compare_eq_eq.mp (Result.ok_injective (hc.symm.trans hx))
  · rw [hc, Nat.compare_eq_eq.mpr hv]
  · exact Nat.compare_eq_gt.mp (Result.ok_injective (hc.symm.trans hx))
  · rw [hc, Nat.compare_eq_gt.mpr hv]

/-- `checked_shl_64` returns the value times `2^64` exactly when that product is below `2^256`,
    and `U256Overflow` otherwise. -/
theorem checked_shl_64_exact (h : Refines m) (a : Array Std.U64 4#usize) :
    (value a * 2 ^ 64 < 2 ^ 256 →
      ∃ b, m.checked_shl_64 a = ok (.Ok b) ∧ value b = value a * 2 ^ 64) ∧
    (2 ^ 256 ≤ value a * 2 ^ 64 →
      ∃ e, m.checked_shl_64 a = ok (.Err e) ∧ m.math e = .U256Overflow) := by
  obtain ⟨r, hr, hok, herr⟩ := h.checked_shl_64 a
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨b, rfl, hb⟩ := hok (by omega)
    exact ⟨b, hr, hb⟩
  · obtain ⟨e, rfl, he⟩ := herr (by omega)
    exact ⟨e, hr, he⟩

/-- `try_u64` of `from_u64 v` returns `v`. -/
theorem try_u64_from_u64 (h : Refines m) (v : Std.U64) {a : Array Std.U64 4#usize}
    (ha : m.from_u64 v = ok a) : m.try_u64 a = ok (.Ok v) := by
  obtain ⟨a', ha', hv⟩ := h.from_u64 v
  have e : a' = a := Result.ok_injective (ha'.symm.trans ha)
  rw [e] at hv
  obtain ⟨r, hr, hok, -⟩ := h.try_u64 a
  have hlt : v.val < 2 ^ 64 := by have h := v.hBounds; simpa [UScalarTy.numBits] using h
  obtain ⟨w, rfl, hw⟩ := hok (by omega)
  rw [hr, UScalar.eq_of_val_eq (hw.trans hv)]

/-- `try_u64` returns a value exactly when the `U256` is below `2^64`. -/
theorem try_u64_ok_iff (h : Refines m) (a : Array Std.U64 4#usize) :
    (∃ v, m.try_u64 a = ok (.Ok v)) ↔ value a < 2 ^ 64 := by
  obtain ⟨r, hr, hok, herr⟩ := h.try_u64 a
  constructor
  · rintro ⟨v, hv⟩
    rw [hr] at hv
    by_cases hlt : value a < 2 ^ 64
    · exact hlt
    · obtain ⟨e, he, -⟩ := herr (by omega)
      rw [he] at hv
      simp at hv
  · intro hv
    obtain ⟨w, rfl, -⟩ := hok hv
    exact ⟨w, hr⟩

end Headline.U256
