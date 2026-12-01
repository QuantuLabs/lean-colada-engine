/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the arithmetic of `session` (module copy)

Module copy of the hand specification `Spec/Session.lean`
(the arithmetic of `session.rs`: loss, net return, terminal value, duration, confidence),
for the Lean `module` proofs: the same declarations word for word, in the namespace
`RealSpec.SessionArithM`.

A hand-written model. `negAbs`, `netReturnBps` and `effTerminal` are the value each function
returns on success; on the inputs where the Rust returns `Overflow` they still give a number. The
complete result of each extracted function, the refusals with the inputs on which each is returned,
is stated by `Interface.SessionArith.Refines`.
-/

@[expose] public section

namespace RealSpec.SessionArithM

/-- The value `negative_pnl_abs` (session.rs:44) returns on success: the magnitude of a loss, `0`
    for a gain. At `i128::MIN` the Rust returns `Overflow` (`checked_neg`), where this gives
    `2^127`; the complete result is the field `negative_pnl_abs` of
    `Interface.SessionArith.Refines`. -/
def negAbs (p : Int) : Nat := if 0 ≤ p then 0 else p.natAbs

/-- The value `net_return_bps` (session.rs:15) returns on success: `0` for a zero basis; otherwise
    `|p| * 10000 / basis`, at most `10000` and negated for a loss, at most `20000` for a gain. For a
    nonzero basis the Rust returns `Overflow` when `|p| * 10000` passes `u128::MAX` (the
    `checked_mul` at session.rs:24, and `negative_pnl_abs` at `i128::MIN`), where this still gives
    a capped return; the complete result is the field `net_return_bps` of
    `Interface.SessionArith.Refines`. -/
def netReturnBps (basis : Nat) (p : Int) : Int :=
  if basis = 0 then 0
  else if p < 0 then -((min (p.natAbs * 10000 / basis) 10000 : Nat) : Int)
  else ((min (p.natAbs * 10000 / basis) 20000 : Nat) : Int)

theorem netReturnBps_ge (basis : Nat) (p : Int) : -10000 ≤ netReturnBps basis p := by
  unfold netReturnBps
  generalize p.natAbs * 10000 / basis = q
  split <;> (try split) <;> omega

theorem netReturnBps_le (basis : Nat) (p : Int) : netReturnBps basis p ≤ 20000 := by
  unfold netReturnBps
  generalize p.natAbs * 10000 / basis = q
  split <;> (try split) <;> omega

/-- A loss never gives a positive return. -/
theorem netReturnBps_nonpos_of_loss (basis : Nat) {p : Int} (h : p < 0) :
    netReturnBps basis p ≤ 0 := by
  unfold netReturnBps
  generalize p.natAbs * 10000 / basis = q
  split <;> (try split) <;> omega

/-- A gain never gives a negative return. -/
theorem netReturnBps_nonneg_of_gain (basis : Nat) {p : Int} (h : 0 ≤ p) :
    0 ≤ netReturnBps basis p := by
  unfold netReturnBps
  generalize p.natAbs * 10000 / basis = q
  split <;> (try split) <;> omega

/-- The value `effective_terminal_value` (session.rs:33) returns on success: `basis + p`, floored
    at `0`. The Rust returns `Overflow` for a gain when `basis + p` passes `u128::MAX` (the
    `checked_add` at session.rs:35) and for `p = i128::MIN`, where this still gives a number; the
    complete result is the field `effective_terminal_value` of `Interface.SessionArith.Refines`. -/
def effTerminal (basis : Nat) (p : Int) : Nat := ((basis : Int) + p).toNat

/-- After a loss the terminal value is at most the basis. -/
theorem effTerminal_le_of_loss (basis : Nat) {p : Int} (h : p ≤ 0) :
    effTerminal basis p ≤ basis := by
  unfold effTerminal; omega

/-- The loss branch of the Rust (`basis.saturating_sub(negative_pnl_abs(p).min(basis))`) is
    `effTerminal`. -/
theorem effTerminal_loss (basis : Nat) {p : Int} (h : p < 0) :
    basis - min p.natAbs basis = effTerminal basis p := by
  unfold effTerminal; omega

/-- `duration_is_long_lived` (session.rs:165): more than 7 days, counted in slots
    (`7 * 24 * 60 * 60 * 5 / 2` = 1,512,000) or in seconds (604,800). -/
def longLived (slotDelta : Nat) (unixDelta : Int) : Bool :=
  decide (1512000 < slotDelta ∨ 604800 < unixDelta)

/-- `legit_confidence_bps` (session.rs:241) once the review flag test passed and both metrics
    read as non-negative: `n` resolved cycles and `basis` the qualifying basis (quote e6). -/
def confidence (n basis : Nat) : Nat :=
  if n = 0 ∨ basis = 0 then 0
  else min (min (min n (basis / 10000000000) * 500) 4000 + min (basis * 6000 / 250000000000) 6000)
    10000

/-- The confidence is at most 10,000 basis points. -/
theorem confidence_le (n basis : Nat) : confidence n basis ≤ 10000 := by
  unfold confidence
  split
  · omega
  · exact Nat.min_le_right _ _

end RealSpec.SessionArithM
