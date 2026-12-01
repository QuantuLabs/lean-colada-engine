/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `accounting::solvency::spend_funded_loss`

Hand specification of `accounting::solvency::spend_funded_loss` (solvency.rs:530, programs/engine
at the program candidate d8a4d29f), on integers; nothing here is extracted. Its comment: "Funded
allowance after a close: a winning close spends its gross credit, a losing close adds back its
covered loss." The market's funded loss is a remaining allowance below `2^64` and a spent total
below `2^128`.

A hand-written model: `Interface.SolvencyClose` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.SolvencyClose

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The largest `u128`. -/
def U128_MAX : Nat := 2 ^ 128 - 1

/-- `spend_funded_loss` on the market's funded loss `(remaining, spent)`, or `none` when the market
    has none, the position's allocated atoms and entry notional, the close's loss and gross credit.
    A market without a funded loss gets none. Refused (`none`: `ExecutionBoundsExceeded`) when the
    loss is above the allocated atoms, the gross credit above the entry notional or above the
    remaining allowance, or the spent total plus the gross credit passes `2^128 − 1`. Otherwise
    the remaining allowance loses the gross credit and gains the loss, capped at `2^64 − 1`, and
    the spent total gains the gross credit. -/
def spend (funded : Option (Nat × Nat)) (allocated entry loss gross : Nat) :
    Option (Option (Nat × Nat)) :=
  match funded with
  | none => some none
  | some (rem, spent) =>
    if allocated < loss ∨ entry < gross ∨ rem < gross ∨ U128_MAX < spent + gross then none
    else some (some (min (rem - gross + loss) U64_MAX, spent + gross))

/-! ## Properties -/

/-- A market without a funded loss gets none. -/
theorem spend_none (allocated entry loss gross : Nat) :
    spend none allocated entry loss gross = some none := rfl

set_option linter.deprecated false in
/-- On a market with a funded loss, the call is refused exactly when the loss is above the
    allocated atoms, the gross credit above the entry notional or above the remaining allowance,
    or the spent total plus the gross credit passes `2^128 − 1`. -/
theorem spend_refused_iff (rem spent allocated entry loss gross : Nat) :
    spend (some (rem, spent)) allocated entry loss gross = none ↔
      (allocated < loss ∨ entry < gross ∨ rem < gross ∨ U128_MAX < spent + gross) := by
  unfold spend
  dsimp only
  by_cases h : allocated < loss ∨ entry < gross ∨ rem < gross ∨ U128_MAX < spent + gross
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun hc => (nomatch hc), fun hc => absurd hc h⟩

set_option linter.deprecated false in
/-- An accepted call: the gross credit was at most the remaining allowance and the entry
    notional, and the loss at most the allocated atoms; the remaining allowance after it is the
    allowance before minus the gross credit plus the loss, capped at `2^64 − 1`; the spent total
    grows by exactly the gross credit and stays at most `2^128 − 1`. -/
theorem spend_ok {rem spent allocated entry loss gross rem' spent' : Nat}
    (h : spend (some (rem, spent)) allocated entry loss gross = some (some (rem', spent'))) :
    gross ≤ rem ∧ gross ≤ entry ∧ loss ≤ allocated ∧ spent' = spent + gross ∧
    spent' ≤ U128_MAX ∧ rem' = min (rem - gross + loss) U64_MAX ∧ rem' ≤ U64_MAX := by
  unfold spend at h
  dsimp only at h
  by_cases hc : allocated < loss ∨ entry < gross ∨ rem < gross ∨ U128_MAX < spent + gross
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    cases h
    refine ⟨by omega, by omega, by omega, rfl, by omega, rfl, Nat.min_le_right _ _⟩

end RealSpec.SolvencyClose
