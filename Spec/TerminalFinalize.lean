/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of `terminal_finalize_economic_position`

Specification of `terminal_finalize_economic_position` (`accounting/terminal.rs:637`) at commit
d8a4d29f: what a terminal finalize checks on a position whose encoding passes. In a pending
episode, a collected position passes with its entry notional cleared, a finalized position
passes unchanged only if it carries nothing, and every other status is refused; outside a
pending episode, a position passes unchanged only with an entry notional of 0. A refusal is
the code of its error.

A hand-written model: `Interface.TerminalFinalize` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace RealSpec.TerminalFinalize

/-- `OperationSequenceMismatch`. -/
def SEQUENCE : Nat := 75
/-- `InvalidAccountData`. -/
def INVALID_DATA : Nat := 2 ^ 32 + 2

/-- The status of a position (`PositionStatusVNext`). -/
inductive Status where
  | vacant | initialized | open | collected | finalized | liquidated
  deriving DecidableEq

/-- The fields of a position that `terminal_finalize_economic_position` reads: the episode
    pending flag, the status, the terminal transition nonce, the signed size, the entry price,
    the entry notional, the pnl remainder, the funding checkpoint and remainder, the allocated
    atoms and the terminal gross credit. -/
structure Pos where
  pending : Nat
  status : Status
  transitionNonce : Nat
  size : Int
  entryPrice : Nat
  notional : Nat
  pnlRemainder : Int
  fundingCheckpoint : Int
  fundingRemainder : Int
  atoms : Nat
  grossCredit : Nat

/-- A position that carries nothing: its terminal transition nonce, signed size, entry price,
    entry notional, pnl remainder, funding checkpoint, funding remainder, allocated atoms and
    terminal gross credit are all 0. -/
abbrev Pos.empty (p : Pos) : Prop :=
  p.transitionNonce = 0 ∧ p.size = 0 ∧ p.entryPrice = 0 ∧ p.notional = 0 ∧ p.pnlRemainder = 0 ∧
    p.fundingCheckpoint = 0 ∧ p.fundingRemainder = 0 ∧ p.atoms = 0 ∧ p.grossCredit = 0

/-- `terminal_finalize_economic_position` once the encoding of the position passes: `.ok true`
    returns the position with its entry notional set to 0, `.ok false` returns it unchanged,
    `.error c` refuses it with the code `c`. -/
def finalize (p : Pos) : Except Nat Bool :=
  if p.pending = 1 then
    match p.status with
    | .collected => .ok true
    | .finalized => if p.empty then .ok false else .error SEQUENCE
    | _ => .error SEQUENCE
  else if p.notional ≠ 0 then .error INVALID_DATA
  else .ok false

/-- When `finalize` lets the position through unchanged, its entry notional is already 0. -/
theorem finalize_false_notional {p : Pos} (h : finalize p = .ok false) : p.notional = 0 := by
  unfold finalize at h
  by_cases hp : p.pending = 1
  · rw [if_pos hp] at h
    cases hs : p.status <;> rw [hs] at h <;> try cases h
    by_cases he : p.empty
    · exact he.2.2.2.1
    · rw [if_neg he] at h; cases h
  · rw [if_neg hp] at h
    by_cases hn : p.notional ≠ 0
    · rw [if_pos hn] at h; cases h
    · exact Decidable.byContradiction hn

end RealSpec.TerminalFinalize
