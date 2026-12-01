/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CloseoutCap

/-!
# Hand specification of `candidate_freeze_terminal_coverage_core_vnext`

Hand specification of `candidate_freeze_terminal_coverage_core_vnext`
(accounting/terminal.rs:332) at the program candidate d8a4d29f: the link between the market
margin account and the market solvency account, then seventeen tests (a settled market with no
allocated user atoms and no pending settler reward; a terminal solvency account in its collecting
phase, with no funding freeze slot, terminal asset, coverage or terminal prices written yet; no
matcher inventory or obligation; no position obligation, open liability bound or gross
aggregate). Then the quote value of the backing at the collateral's lower price, as
`quote_e6_floor_wide` answers (a parameter: its value or the code of its error), narrowed to 64
bits as `try_u64().unwrap_or(u64::MAX)` reads it and capped at the terminal positive quote total:
the terminal asset. Its coverage is the asset over the total in Q64, rounded down, and `2^64` for
a total of 0; with a funded loss, a coverage other than `2^64` is refused. Integers, no extracted
code; the accounts are read through the fields the function reads. The fields the function
writes are stated in `Interface/FreezeCore.lean`. A refusal is the code of its error.

A hand-written model: `Interface.FreezeCore` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.FreezeCoreM
open RealSpec.CloseoutCap (narrow)

/-- `Overflow`, read through `EngineError::Custom`. -/
def OVERFLOW : Nat := 12
/-- `CollateralProfileMismatch`, read through `EngineError::Custom`. -/
def PROFILE : Nat := 73
/-- `OperationSequenceMismatch`, read through `EngineError::Custom`. -/
def SEQUENCE : Nat := 75
/-- `CollateralConservationViolation`, read through `EngineError::Custom`. -/
def CONSERVATION : Nat := 77

/-- The fields the freeze reads: whether the two accounts are linked (the same market, market
    incarnation, collateral descriptor and descriptor hash); of the margin account, whether it is
    settled, its allocated user atoms and its pending settler reward atoms; of the solvency
    account, whether it is terminal and collecting, its funding freeze slot, its terminal asset,
    coverage and lower and upper prices, its position obligation count, its open positive
    liability bound, its three gross aggregates (the last one the value of a 192-bit number), its
    terminal positive quote total, whether it holds a funded loss, its transition nonce and its
    solvency revision; and the matcher inventory and obligation count given to the function. -/
structure In where
  linked : Bool
  settled : Bool
  allocatedUser : Nat
  pendingReward : Nat
  terminal : Bool
  collecting : Bool
  frozenAt : Nat
  asset : Nat
  coverage : Nat
  pLo : Nat
  pHi : Nat
  matcherInventory : Int
  matcherCount : Nat
  positionCount : Nat
  openUpper : Nat
  grossFloor : Nat
  grossEntry : Nat
  grossFunding : Nat
  total : Nat
  fundedLoss : Bool
  nonce : Nat
  revision : Nat

/-- The seventeen tests, in the order of the Rust; each one failed is refused with
    `OperationSequenceMismatch`. -/
def ready (i : In) : Bool :=
  i.settled && decide (i.allocatedUser = 0) && decide (i.pendingReward = 0) && i.terminal &&
    i.collecting && decide (i.frozenAt = 0) && decide (i.asset = 0) && decide (i.coverage = 0) &&
    decide (i.pLo = 0) && decide (i.pHi = 0) && decide (i.matcherInventory = 0) &&
    decide (i.matcherCount = 0) && decide (i.positionCount = 0) && decide (i.openUpper = 0) &&
    decide (i.grossFloor = 0) && decide (i.grossEntry = 0) && decide (i.grossFunding = 0)

/-- The tests before the conversion: `CollateralProfileMismatch` when the accounts are not linked,
    `OperationSequenceMismatch` when one of the seventeen tests fails. -/
def checks (i : In) : Except Nat Unit :=
  if i.linked = false then .error PROFILE
  else if ready i = false then .error SEQUENCE
  else .ok ()

/-- The coverage of `asset` over `total` in Q64: `2^64` for a total of 0, otherwise
    `asset · 2^64 / total` rounded down. -/
def coverage (asset total : Nat) : Nat := if total = 0 then 2 ^ 64 else asset * 2 ^ 64 / total

/-- What the freeze computes: the terminal asset, its coverage, the next transition nonce and the
    next solvency revision. -/
structure Out where
  asset : Nat
  coverage : Nat
  nonce : Nat
  revision : Nat

/-- `candidate_freeze_terminal_coverage_core_vnext`, with `quote` the answer of
    `quote_e6_floor_wide` on the margin's backing atoms, the last observation's lower price and the
    collateral decimals. -/
def freeze (quote : Except Nat Nat) (i : In) : Except Nat Out :=
  match checks i with
  | .error c => .error c
  | .ok _ =>
    match quote with
    | .error c => .error c
    | .ok w =>
      if i.fundedLoss = true ∧ coverage (min (narrow w) i.total) i.total ≠ 2 ^ 64 then
        .error CONSERVATION
      else if 2 ^ 64 ≤ i.nonce + 1 then .error OVERFLOW
      else if 2 ^ 64 ≤ i.revision + 1 then .error OVERFLOW
      else .ok ⟨min (narrow w) i.total, coverage (min (narrow w) i.total) i.total, i.nonce + 1,
        i.revision + 1⟩

end RealSpec.FreezeCoreM
