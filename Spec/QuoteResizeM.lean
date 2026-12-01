/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.QuoteAdmitM

/-!
# Specification of `position_resize` (module copy)

Hand-written specification of `position_resize`, `programs/engine/src/quote/execution.rs`
(commit 006d4f53), on natural numbers and integers. Nothing here is extracted.

A hand-written model: `Interface.QuoteExecution` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.QuoteResizeM
open RealSpec.QuoteAdmitM

/-- `MatcherError::VNextPositionState`. -/
def VNEXT_POSITION_STATE : Nat := 55

/-- `PositionResize`. -/
inductive Resize where
  | open_
  | increase
  | decrease
  | closeFull

/-- The position fields `position_resize` reads. -/
structure Pos where
  status : Nat
  size : Int
  entryPrice : Nat
  entryNotional : Nat
  pnlRemainder : Int
  fundingCheckpoint : Int
  fundingRemainder : Int
  forcedRev : Nat
  finalNonce : Nat
  terminalNonce : Nat

/-- The checks of an existing position (execution.rs:342-354), in the Rust order, then the
    classification: an open on the same side is `Increase`; a full close on the other side is
    `CloseFull` at the exact size, `Decrease` below it, refused above it; anything else refused. -/
def resizeExisting (isOpen isCloseFull : Bool) (p : Pos) (delta : Int) : Except Nat Resize :=
  if p.status ≠ 2 then .error VNEXT_POSITION_STATE
  else if p.size = 0 then .error VNEXT_POSITION_STATE
  else if p.size = -2 ^ 63 then .error VNEXT_POSITION_STATE
  else if p.entryPrice = 0 then .error VNEXT_POSITION_STATE
  else if p.entryNotional ≠ p.size.natAbs then .error VNEXT_POSITION_STATE
  else if p.pnlRemainder ≠ 0 then .error VNEXT_POSITION_STATE
  else if fundingRemainderCanonical p.size p.fundingRemainder = true then
    if p.finalNonce ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.terminalNonce ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.forcedRev ≠ 0 then .error VNEXT_POSITION_STATE
    else if isOpen = true then
      if (0 < p.size ↔ 0 < delta) then .ok .increase else .error VNEXT_POSITION_STATE
    else if isCloseFull = true then
      if (0 < p.size ↔ 0 < delta) then .error VNEXT_POSITION_STATE
      else if p.size.natAbs < delta.natAbs then .error VNEXT_POSITION_STATE
      else if delta.natAbs = p.size.natAbs then .ok .closeFull
      else .ok .decrease
    else .error VNEXT_POSITION_STATE
  else .error VNEXT_POSITION_STATE

/-- `position_resize` (execution.rs:319): a zero or `i64::MIN` delta is refused; an open on an
    empty slot (status 1) is `Open` when the nine fields the Rust checks are zero (size, entry
    price, entry notional, PnL remainder, funding checkpoint, funding remainder, forced revision,
    final nonce, terminal nonce), refused otherwise; any other case goes through the
    existing-position checks. -/
def positionResize (isOpen isCloseFull : Bool) (p : Pos) (delta : Int) : Except Nat Resize :=
  if delta = 0 then .error VNEXT_POSITION_STATE
  else if delta = -2 ^ 63 then .error VNEXT_POSITION_STATE
  else if isOpen = true ∧ p.status = 1 then
    if p.size ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.entryPrice ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.entryNotional ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.pnlRemainder ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.fundingCheckpoint ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.fundingRemainder ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.forcedRev ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.finalNonce ≠ 0 then .error VNEXT_POSITION_STATE
    else if p.terminalNonce ≠ 0 then .error VNEXT_POSITION_STATE
    else .ok .open_
  else resizeExisting isOpen isCloseFull p delta

end RealSpec.QuoteResizeM
