/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CandOpen

/-!
# Headline theorems on the extracted open cost of the candidate source c28dc4d3

Headline theorems on the extracted open cost of the CANDIDATE source c28dc4d3, from
`Interface.CandOpen` and the properties in `Spec/CandOpenM.lean`.

Rust source: `quote/execution.rs` under `programs/engine/src` at commit c28dc4d3, as
`Interface.CandOpen` gives it.

The theorems take the `Refines` statements of `Interface.CandOpen` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CandOpen
open Interface.CandOpen RealSpec.CandOpenM

variable {m : Model}

/-- The open cost never panics or fails, for every input. -/
theorem open_cost_never_fails (h : Refines m) (delta : Std.I64) (point exec : Std.U64) :
    ∃ r, m.open_cost_quote_e6 delta point exec = ok r := by
  obtain ⟨r, hr, -⟩ := h.open_cost_quote_e6 delta point exec
  exact ⟨r, hr⟩

/-- When the extracted open cost answers `c`, the point is not zero and `c` is what the price
    spread would have cost, rounded against the trader:
    `|delta| · adverse ≤ c · point < |delta| · adverse + point`; and `c = 0` when the execution
    price is at the point or on the trader's side of it. -/
theorem open_cost_rounded_against_trader (h : Refines m) {delta : Std.I64} {point exec c : Std.U64}
    (hc : m.open_cost_quote_e6 delta point exec = ok (.Ok c)) :
    point.val ≠ 0 ∧ c.val = openCost delta.val point.val exec.val ∧
      delta.val.natAbs * adverse delta.val point.val exec.val ≤ c.val * point.val ∧
      c.val * point.val < delta.val.natAbs * adverse delta.val point.val exec.val + point.val ∧
      ((0 < delta.val ∧ exec.val ≤ point.val) ∨ (delta.val ≤ 0 ∧ point.val ≤ exec.val) →
        c.val = 0) := by
  have hs := (h.open_cost_quote_e6 delta point exec).ok_spec hc
  by_cases hp : point.val = 0
  · rw [if_pos hp] at hs; cases hs
  rw [if_neg hp] at hs
  by_cases hf : openCost delta.val point.val exec.val ≤ 2 ^ 64 - 1
  · rw [if_pos hf] at hs
    have hcv : c.val = openCost delta.val point.val exec.val := (Except.ok.inj hs).symm
    refine ⟨hp, hcv, ?_, ?_, ?_⟩
    · rw [hcv]; exact openCost_ge _ _ (Nat.pos_of_ne_zero hp)
    · rw [hcv]; exact openCost_lt _ _ (Nat.pos_of_ne_zero hp)
    · intro hfav; rw [hcv]; exact openCost_favourable _ _ _ hfav
  · rw [if_neg hf] at hs; cases hs

/-- A zero point is refused with `InvalidOraclePrice`. -/
theorem open_cost_zero_point (h : Refines m) (delta : Std.I64) (exec : Std.U64) {point : Std.U64}
    (hp : point.val = 0) :
    ∃ e, m.open_cost_quote_e6 delta point exec = ok (.Err e) ∧ m.code e = INVALID_ORACLE_PRICE :=
  (h.open_cost_quote_e6 delta point exec).spec_err (by rw [if_pos hp])

end Headline.CandOpen
