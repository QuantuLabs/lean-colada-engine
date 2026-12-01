/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the protective settlement timeout rule of `accounting::liquidation`

The protective settlement timeout rule of `accounting::liquidation`
(`validate_protective_settlement_timeout_vnext`, liquidation.rs:138) at the program candidate
d8a4d29f, on integer values.

A hand-written model: `Interface.ProtectiveTimeout` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace RealSpec.ProtectiveTimeout

/-- The eight states of `MarketLifecycleVNext` (state/accounts.rs:47). -/
inductive Lifecycle where
  | unfunded
  | active
  | closeOnly
  | safetyOnly
  | settled
  | cancelledUnfunded
  | initialLpPending
  | closed
  deriving DecidableEq

/-- The largest `i64`. -/
def I64_MAX : Int := 9223372036854775807

/-- `PROTECTIVE_SETTLEMENT_TIMEOUT_SLOTS` (liquidation.rs:10). -/
def TIMEOUT_SLOTS : Nat := 43200

/-- `PROTECTIVE_SETTLEMENT_TIMEOUT_SECS` (liquidation.rs:11). -/
def TIMEOUT_SECS : Int := 18000

/-- The code of `ColadaError::ProtectiveSettlementNotEligible` (error.rs:77). -/
def NOT_ELIGIBLE : Nat := 109

/-- A protective settlement is admitted when the market is `CloseOnly` or `SafetyOnly`, a non-oracle
    incident is active, the slot is at least `TIMEOUT_SLOTS` past the incident's slot, and the
    unix time is at least `TIMEOUT_SECS` past the incident's unix time, with the time difference
    inside `i64`. -/
def admitted (status : Lifecycle) (incident : Bool) (slot enteredSlot : Nat)
    (now enteredTs : Int) : Bool :=
  decide ((status = .closeOnly ∨ status = .safetyOnly) ∧ incident = true ∧
    enteredSlot + TIMEOUT_SLOTS ≤ slot ∧ TIMEOUT_SECS ≤ now - enteredTs ∧
    now - enteredTs ≤ I64_MAX)

/-- The answer: `Ok` when admitted, the code `NOT_ELIGIBLE` otherwise. -/
def rule (status : Lifecycle) (incident : Bool) (slot enteredSlot : Nat) (now enteredTs : Int) :
    Except Nat Unit :=
  if admitted status incident slot enteredSlot now enteredTs then .ok () else .error NOT_ELIGIBLE

end RealSpec.ProtectiveTimeout
