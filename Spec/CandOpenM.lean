/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the open cost of the candidate source

Hand specification of the CANDIDATE open cost of the program integration branch
(programs/engine/src/quote/execution.rs:118, commit c28dc4d3), as a Lean `module`: the adverse
price distance `adverse` and the spread cost `openCost`. Integers only, nothing extracted.

A hand-written model: `Interface.CandOpen` states the equality of the extracted functions with it.
-/

@[expose] public section
namespace RealSpec.CandOpenM

/-- The distance of the execution price from the point, counted against the trader: for a buy
    (`delta > 0`) `execution − point`, for a sell `point − execution`; zero when the execution
    price is on the trader's side of the point. -/
def adverse (delta : Int) (point exec : Nat) : Nat :=
  if 0 < delta then exec - point else point - exec

/-- `open_cost_quote_e6` (quote/execution.rs:118): what the price spread would have cost an Open of
    signed notional `delta` (quote e6). At the point the notional buys `|delta| / point` units;
    filling them at the execution price costs `adverse` more per unit. Rounded up:
    `⌈|delta| · adverse / point⌉`. This is the value on success: the Rust refuses a zero point with
    `InvalidOraclePrice` (where this formula gives `0`) and a cost above `u64::MAX` with
    `Overflow`; the complete `Result` is `Interface.CandOpen.Refines.open_cost_quote_e6`. -/
def openCost (delta : Int) (point exec : Nat) : Nat :=
  (delta.natAbs * adverse delta point exec + point - 1) / point

theorem ceil_zero (p : Nat) : (0 + p - 1) / p = 0 := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; rfl
  · exact Nat.div_eq_of_lt (by omega)

/-- Rounded against the trader: never below the exact spread cost `|delta| · adverse / point`. -/
theorem openCost_ge (delta : Int) {point : Nat} (exec : Nat) (hp : 0 < point) :
    delta.natAbs * adverse delta point exec ≤ openCost delta point exec * point := by
  unfold openCost
  generalize delta.natAbs * adverse delta point exec = a
  have h1 := Nat.div_add_mod (a + point - 1) point
  have h2 := Nat.mod_lt (a + point - 1) hp
  rw [Nat.mul_comm]
  omega

/-- Less than one quote unit (10^-6) above the exact spread cost. -/
theorem openCost_lt (delta : Int) {point : Nat} (exec : Nat) (hp : 0 < point) :
    openCost delta point exec * point < delta.natAbs * adverse delta point exec + point := by
  unfold openCost
  generalize delta.natAbs * adverse delta point exec = a
  have h1 := Nat.div_add_mod (a + point - 1) point
  rw [Nat.mul_comm]
  omega

/-- Zero when the execution price is at the point or on the trader's side of it. -/
theorem openCost_favourable (delta : Int) (point exec : Nat)
    (h : (0 < delta ∧ exec ≤ point) ∨ (delta ≤ 0 ∧ point ≤ exec)) :
    openCost delta point exec = 0 := by
  have ha : adverse delta point exec = 0 := by
    unfold adverse; split <;> omega
  unfold openCost; rw [ha, Nat.mul_zero]
  exact ceil_zero point

/-- Zero for a zero notional. -/
theorem openCost_zero_notional (point exec : Nat) : openCost 0 point exec = 0 := by
  unfold openCost
  rw [show (0 : Int).natAbs = 0 from rfl, Nat.zero_mul]
  exact ceil_zero point

end RealSpec.CandOpenM
