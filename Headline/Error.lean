/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Error

/-!
# Headline theorems on the extracted `error` conversions

Headline theorems on the extracted `error` conversions, from `Interface.Error`.

Rust source: `error.rs` under `programs/engine/src` at commit 8f7606dd, as `Interface.Error` gives
it.

The theorems take the `Refines` statements of `Interface.Error` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Error
open Interface.Error

variable {m : Model}

/-- `From<ColadaError>` never fails, and the code is the variant's number, below `2^32` (the range
    of `Custom` codes). -/
theorem from_colada_code (h : Refines m) (e : m.Colada) :
    ∃ r, m.from_colada e = ok r ∧ m.code r = m.coladaNum e ∧ m.code r < 2 ^ 32 := by
  obtain ⟨r, hr, hc⟩ := h.from_colada e
  exact ⟨r, hr, hc, hc ▸ h.colada_lt e⟩

/-- `From<MatcherError>` never fails, and the code is the variant's number, below `2^32`. -/
theorem from_matcher_code (h : Refines m) (e : m.Matcher) :
    ∃ r, m.from_matcher e = ok r ∧ m.code r = m.matcherNum e ∧ m.code r < 2 ^ 32 := by
  obtain ⟨r, hr, hc⟩ := h.from_matcher e
  exact ⟨r, hr, hc, hc ▸ h.matcher_lt e⟩

/-- The codes `From<MathError>` reports, over every `MathError`, are exactly 12 (`Overflow`),
    13 (`Underflow`), 22 (`InsufficientBalance`), 29 (`InvalidOraclePrice`) and 72
    (`InvalidCollateralProfile`). -/
theorem from_math_codes (h : Refines m) (c : Nat) :
    (∃ e r, m.from_math e = ok r ∧ m.code r = c) ↔ c ∈ [12, 13, 22, 29, 72] := by
  constructor
  · rintro ⟨e, r, hr, rfl⟩
    obtain ⟨r', hr', hc⟩ := h.from_math e
    rw [Result.ok_injective (hr.symm.trans hr'), hc]
    generalize m.math e = x
    cases x <;> simp [mathCode]
  · intro hc
    have hsome : ∃ x : MathErr, mathCode x = c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.U256Overflow, rfl⟩
      · exact ⟨.U256Underflow, rfl⟩
      · exact ⟨.InsufficientFreeAtoms, rfl⟩
      · exact ⟨.ZeroPrice, rfl⟩
      · exact ⟨.InvalidDecimals, rfl⟩
    obtain ⟨x, hx⟩ := hsome
    obtain ⟨e, he⟩ := h.math_surj x
    obtain ⟨r, hr, hcode⟩ := h.from_math e
    exact ⟨e, r, hr, by rw [hcode, he, hx]⟩

/-- `From<MathError>` never fails; the four overflow-like errors (`OutOfEnvelope`,
    `U256Overflow`, `ZeroDenominator`, `InvalidNarrowing`) report 12 (`Overflow`), `ZeroPrice`
    and `InvertedPriceBounds` report 29 (`InvalidOraclePrice`). -/
theorem from_math_code (h : Refines m) (e : m.Math) :
    ∃ r, m.from_math e = ok r ∧ m.code r = mathCode (m.math e) ∧
      (m.math e ∈ [.OutOfEnvelope, .U256Overflow, .ZeroDenominator, .InvalidNarrowing] →
        m.code r = 12) ∧
      (m.math e ∈ [.ZeroPrice, .InvertedPriceBounds] → m.code r = 29) := by
  obtain ⟨r, hr, hc⟩ := h.from_math e
  refine ⟨r, hr, hc, fun hm => ?_, fun hm => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 <;> simp [hc, h1, mathCode]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 <;> simp [hc, h1, mathCode]

end Headline.Error
