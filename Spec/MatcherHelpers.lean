/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.MatcherPositionCodec

/-!
# The lifecycle helpers of `PositionAuthorizationLocatorVNext::decode`

Hand specification of the eight helpers that the lifecycle check of
`PositionAuthorizationLocatorVNext::decode` (`programs/engine/src/state/matcher.rs:547`, program
commit 5b65de6c, engine tree 35112c97) calls: `closed_without_pending` (:581), `pending_invalid`
(:586), `status2_invalid` (:597), `status3_invalid` (:602), `status45_invalid` (:607),
`open_closed_invalid` (:612), `ts_without_slot` (:617) and `slot_without_terminal` (:622).

Each argument is a value: the bytes of the account as natural numbers, the `u8` and `u64`
arguments as their values, and the `i64` closed time as its 64 bits read as a natural number
(it is only compared with zero). Seven helpers answer a boolean. `pending_invalid` reads the
`u64` at byte 272 when the position has a pending close and a status from 2 to 5, so it answers a
boolean or the error code of `MatcherError::VNextAccountLength` (`EngineError::Custom(40)`).

Plain Lean; nothing here is extracted. This file does not establish that the extracted helpers
answer these values: that is the statement of `Interface.MatcherHelpers`.
-/

@[expose] public section

namespace Spec.MatcherHelpers
open Spec.MatcherPositionCodec (u64 VNEXT_ACCOUNT_LENGTH)

/-- `closed_without_pending` (matcher.rs:581): no pending close, with a closed slot or a closed
    time that is not zero. -/
def closedWithoutPending (pending closedSlot closedTs : Nat) : Bool :=
  pending == 0 && (closedSlot != 0 || closedTs != 0)

/-- `status2_invalid` (matcher.rs:597): status 2 with a final or a terminal nonce that is not
    zero. -/
def status2Invalid (status terminalNonce finalNonce : Nat) : Bool :=
  status == 2 && (finalNonce != 0 || terminalNonce != 0)

/-- `status3_invalid` (matcher.rs:602): status 3 with a zero terminal nonce, a final nonce that is
    not zero, or a zero closed slot. -/
def status3Invalid (status closedSlot terminalNonce finalNonce : Nat) : Bool :=
  status == 3 && (terminalNonce == 0 || finalNonce != 0 || closedSlot == 0)

/-- `status45_invalid` (matcher.rs:607): status 4 or 5 with a zero final nonce, or with a terminal
    nonce that is not zero and a zero closed slot. -/
def status45Invalid (status closedSlot terminalNonce finalNonce : Nat) : Bool :=
  (status == 4 || status == 5) && (finalNonce == 0 || (terminalNonce != 0 && closedSlot == 0))

/-- `open_closed_invalid` (matcher.rs:612): a status other than 3, 4 and 5 with a closed slot or
    a closed time that is not zero. -/
def openClosedInvalid (status closedSlot closedTs : Nat) : Bool :=
  !(status == 3 || status == 4 || status == 5) && (closedSlot != 0 || closedTs != 0)

/-- `ts_without_slot` (matcher.rs:617): a zero closed slot with a closed time that is not
    zero. -/
def tsWithoutSlot (closedSlot closedTs : Nat) : Bool :=
  closedSlot == 0 && closedTs != 0

/-- `slot_without_terminal` (matcher.rs:622): a zero terminal nonce with a closed slot that is
    not zero. -/
def slotWithoutTerminal (closedSlot terminalNonce : Nat) : Bool :=
  terminalNonce == 0 && closedSlot != 0

/-- `pending_invalid` (matcher.rs:586) on every input: `false` without a pending close; `true`
    for a pending close with a status outside 2 to 5; otherwise the error code 40 when the account
    is shorter than 280 bytes (the `u64` at byte 272 is not inside it), and else `true` exactly
    when that `u64` is zero or one of the six checks of the status, slot and nonces holds. -/
def pendingInvalid (data : List Nat)
    (pending status closedSlot closedTs terminalNonce finalNonce : Nat) : Except Nat Bool :=
  if pending == 0 then .ok false
  else if !(status == 2 || status == 3 || status == 4 || status == 5) then .ok true
  else if data.length < 280 then .error VNEXT_ACCOUNT_LENGTH
  else .ok (u64 data 272 == 0 || status2Invalid status terminalNonce finalNonce ||
    status3Invalid status closedSlot terminalNonce finalNonce ||
    status45Invalid status closedSlot terminalNonce finalNonce ||
    openClosedInvalid status closedSlot closedTs || tsWithoutSlot closedSlot closedTs ||
    slotWithoutTerminal closedSlot terminalNonce)

end Spec.MatcherHelpers
