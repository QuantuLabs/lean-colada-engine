/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes

/-!
# Hand specification of the two position readers of `state/matcher.rs`

Hand specification of the two position readers of `state/matcher.rs`, programs/engine at the
program candidate d8a4d29f: `PositionAuthorizationLocatorVNext::decode` (matcher.rs:547), the
authorization locator of a position account with the lifecycle checks it makes, and
`PositionVNext::decode` (matcher.rs:588), the 416-byte position account. Plain Lean; nothing here
is extracted.

A hand-written model: `Interface.MatcherPositionCodec` states the equality of the extracted
functions with it.
-/

@[expose] public section

namespace Spec.MatcherPositionCodec
open Spec.CodecBytes

/-- `MatcherError::VNextAccountLength`, read as its code: `EngineError::Custom(40)`. -/
def VNEXT_ACCOUNT_LENGTH : Nat := 40
/-- `MatcherError::VNextAccountDiscriminator`: `EngineError::Custom(41)`. -/
def VNEXT_ACCOUNT_DISCRIMINATOR : Nat := 41
/-- `MatcherError::VNextAccountVersion`: `EngineError::Custom(42)`. -/
def VNEXT_ACCOUNT_VERSION : Nat := 42
/-- `MatcherError::VNextAccountReserved`: `EngineError::Custom(43)`. -/
def VNEXT_ACCOUNT_RESERVED : Nat := 43

/-- The byte at `i`, 0 past the end. -/
def byte (b : List Nat) (i : Nat) : Nat := b.getD i 0

/-- The value of the 8 little-endian bytes at `off` (of their 64 bits for an `i64`). -/
def u64 (b : List Nat) (off : Nat) : Nat := leValue (seg b off 8)

/-! ## The authorization locator -/

/-- A `PositionAuthorizationLocatorVNext` (matcher.rs:538): the trading session and the
    authorization lane as their 32 bytes, the lane sequence and the lane id as their values. -/
structure Locator where
  trading_session : List Nat
  authorization_lane : List Nat
  authorization_lane_sequence : Nat
  authorization_lane_id : Nat
  deriving DecidableEq

/-- The locator fields read (matcher.rs:564-569): the trading session at 304, the authorization lane
    at 336, the lane sequence (`u64`) at 368, the lane id (`u16`) at 376. -/
def locatorFields (b : List Nat) : Locator where
  trading_session := seg b 304 32
  authorization_lane := seg b 336 32
  authorization_lane_sequence := u64 b 368
  authorization_lane_id := leValue (seg b 376 2)

/-- The flags byte 413 the locator decoder expects: bit 0 for a nonzero pending byte 378, bit 1
    for a nonzero forced-close kind byte 379. -/
def flags (b : List Nat) : Nat :=
  (if byte b 378 ≠ 0 then 1 else 0) + (if byte b 379 ≠ 0 then 2 else 0)

/-- The lifecycle checks of the locator decoder (matcher.rs:548-562), `true` when it refuses: on
    the pending byte 378, the closed slot (`u64` at 184), the closed timestamp (`i64` at 192, by
    its bits), the open nonce (272), the final nonce (280) and the terminal nonce (288), the flags
    byte 413 and bytes 414..416, given the position's status. -/
def lifecycleBad (b : List Nat) (status : Nat) : Bool :=
  decide (1 < byte b 378) ||
    !(decide (416 ≤ b.length) && seg b 414 2 == zeros 2) ||
    b[413]? != some (flags b) ||
    (byte b 378 == 0 && (u64 b 184 != 0 || u64 b 192 != 0)) ||
    (byte b 378 != 0 &&
      (!(status == 2 || status == 3 || status == 4 || status == 5) || u64 b 272 == 0 ||
        (status == 2 && (u64 b 280 != 0 || u64 b 288 != 0)) ||
        (status == 3 && (u64 b 288 == 0 || u64 b 280 != 0 || u64 b 184 == 0)) ||
        ((status == 4 || status == 5) && (u64 b 280 == 0 || (u64 b 288 != 0 && u64 b 184 == 0))) ||
        (!(status == 3 || status == 4 || status == 5) && (u64 b 184 != 0 || u64 b 192 != 0)) ||
        (u64 b 184 == 0 && u64 b 192 != 0) ||
        (u64 b 288 == 0 && u64 b 184 != 0)))

/-- The shape checks of the locator (matcher.rs:570-582), `true` when they pass: with status 2, a
    nonzero trading session, a nonzero authorization lane, the two different; with another
    status, the four fields zero. -/
def locatorShape (l : Locator) (status : Nat) : Bool :=
  if status = 2 then
    l.trading_session != zeros 32 && l.authorization_lane != zeros 32 &&
      l.trading_session != l.authorization_lane
  else
    l.trading_session == zeros 32 && l.authorization_lane == zeros 32 &&
      l.authorization_lane_sequence == 0 && l.authorization_lane_id == 0

/-- `PositionAuthorizationLocatorVNext::decode(data, status)` (matcher.rs:547):
    `VNextAccountLength` when the data has no byte 378; `VNextAccountReserved` when the lifecycle
    checks or the shape checks fail; otherwise the locator read. -/
def locatorDecode (b : List Nat) (status : Nat) : Except Nat Locator :=
  if b.length ≤ 378 then .error VNEXT_ACCOUNT_LENGTH
  else if lifecycleBad b status then .error VNEXT_ACCOUNT_RESERVED
  else if locatorShape (locatorFields b) status = false then .error VNEXT_ACCOUNT_RESERVED
  else .ok (locatorFields b)

/-! ## The position account -/

/-- A `PositionVNext` (matcher.rs:511): each `[u8; 32]` as its bytes, each unsigned integer as its
    value, `signed_size_quote_e6` (`i64`) and the three `i128` as the value of their bits, the
    accrued flag as a `Bool`. -/
structure Position where
  status : Nat
  bump : Nat
  market : List Nat
  market_incarnation : Nat
  collateral_descriptor : List Nat
  descriptor_hash : List Nat
  trader_root : List Nat
  epoch : Nat
  signed_size_quote_e6 : Nat
  entry_price_parent_mantissa : Nat
  entry_notional_quote_e6 : Nat
  pnl_remainder : Nat
  funding_checkpoint : Nat
  funding_remainder : Nat
  forced_close_reward_revision : Nat
  terminal_gross_credit_quote_e6 : Nat
  open_nonce : Nat
  final_nonce : Nat
  terminal_transition_nonce : Nat
  position_revision : Nat
  forced_close_kind : Nat
  forced_close_beneficiary : List Nat
  forced_close_reward_accrued : Bool
  deriving DecidableEq

/-- `POSITION_DISCRIMINATOR`, `b"posclv16"`. -/
def DISC : List Nat := [112, 111, 115, 99, 108, 118, 49, 54]

/-- The fields `decode` reads (matcher.rs:593-620), each at its offset; `pnl_remainder` is 0 and
    the accrued flag is byte 412 equal to 1. Bytes 184..200 (closed slot and timestamp) and
    304..416 (the locator, the pending byte, the flags) are checked, not kept; bytes 232..244 and
    248..256 are not read. -/
def fields (b : List Nat) : Position where
  status := byte b 9
  bump := byte b 10
  market := seg b 16 32
  market_incarnation := u64 b 48
  collateral_descriptor := seg b 56 32
  descriptor_hash := seg b 88 32
  trader_root := seg b 120 32
  epoch := u64 b 152
  signed_size_quote_e6 := u64 b 160
  entry_price_parent_mantissa := u64 b 168
  entry_notional_quote_e6 := u64 b 176
  pnl_remainder := 0
  funding_checkpoint := leValue (seg b 200 16)
  funding_remainder := leValue (seg b 216 16)
  forced_close_reward_revision := u64 b 256
  terminal_gross_credit_quote_e6 := u64 b 264
  open_nonce := u64 b 272
  final_nonce := u64 b 280
  terminal_transition_nonce := u64 b 288
  position_revision := u64 b 296
  forced_close_kind := byte b 379
  forced_close_beneficiary := seg b 380 32
  forced_close_reward_accrued := byte b 412 == 1

/-- The checks `header` makes (matcher.rs:741): 416 bytes, the discriminator, the version 1 at
    byte 8, bytes 11..16 zero. -/
def header (b : List Nat) : Bool :=
  b.length == 416 && seg b 0 8 == DISC && seg b 8 1 == [1] && seg b 11 5 == zeros 5

/-- The forced-close checks (matcher.rs:626-637), `true` when they pass: the forced-close fields
    all zero (kind, beneficiary, reward revision, accrued flag), or a kind 1 or 2 with a nonzero
    beneficiary, no accrued reward for kind 2, and a status 2 or 3, or 4 with the pending byte 1. -/
def forcedOk (p : Position) (pending : Nat) : Bool :=
  (p.forced_close_kind == 0 && p.forced_close_beneficiary == zeros 32 &&
      p.forced_close_reward_revision == 0 && !p.forced_close_reward_accrued) ||
    ((p.forced_close_kind == 1 || p.forced_close_kind == 2) &&
      p.forced_close_beneficiary != zeros 32 &&
      (p.forced_close_kind == 1 || !p.forced_close_reward_accrued) &&
      (p.status == 2 || p.status == 3 || (p.status == 4 && pending == 1)))

/-- `PositionVNext::decode` (matcher.rs:588), in the order of its checks: the length
    (`VNextAccountLength`), the discriminator (`VNextAccountDiscriminator`), the version byte
    (`VNextAccountVersion`), bytes 11..16, bytes 244..248, an accrued byte 412 above 1, a status
    above 5 (each `VNextAccountReserved`), then the locator decoder on the status (its refusal),
    then the forced-close checks (`VNextAccountReserved`); otherwise the fields read. -/
def decode (b : List Nat) : Except Nat Position :=
  if b.length ≠ 416 then .error VNEXT_ACCOUNT_LENGTH
  else if seg b 0 8 ≠ DISC then .error VNEXT_ACCOUNT_DISCRIMINATOR
  else if seg b 8 1 ≠ [1] then .error VNEXT_ACCOUNT_VERSION
  else if seg b 11 5 ≠ zeros 5 then .error VNEXT_ACCOUNT_RESERVED
  else if seg b 244 4 ≠ zeros 4 then .error VNEXT_ACCOUNT_RESERVED
  else if 1 < byte b 412 then .error VNEXT_ACCOUNT_RESERVED
  else if 5 < byte b 9 then .error VNEXT_ACCOUNT_RESERVED
  else match locatorDecode b (byte b 9) with
    | .error e => .error e
    | .ok _ =>
      if forcedOk (fields b) (byte b 378) then .ok (fields b) else .error VNEXT_ACCOUNT_RESERVED

end Spec.MatcherPositionCodec
