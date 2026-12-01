/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes

/-!
# Hand specification of the runtime record of `state/matcher.rs`

Hand specification of the runtime record of `state/matcher.rs` (`MatcherRuntimeVNext`, 512 bytes),
programs/engine at the program candidate d8a4d29f: the record, with each `[u8; 32]` and the `[u8;
7]` as their bytes, each unsigned integer as its value, each `i64` as the value of its 64 bits
(two's complement); the 512 bytes `encode` writes (matcher.rs:458), and what `decode`
(matcher.rs:376) returns. Plain Lean; nothing here is extracted.

A hand-written model: `Interface.RuntimeCodec` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace Spec.RuntimeCodec
open Spec.CodecBytes

/-- `MatcherError::VNextAccountLength`, read as its code: `EngineError::Custom(40)`. -/
def VNEXT_ACCOUNT_LENGTH : Nat := 40
/-- `MatcherError::VNextAccountDiscriminator`: `EngineError::Custom(41)`. -/
def VNEXT_ACCOUNT_DISCRIMINATOR : Nat := 41
/-- `MatcherError::VNextAccountVersion`: `EngineError::Custom(42)`. -/
def VNEXT_ACCOUNT_VERSION : Nat := 42
/-- `MatcherError::VNextAccountReserved`: `EngineError::Custom(43)`. -/
def VNEXT_ACCOUNT_RESERVED : Nat := 43

/-- A `MatcherRuntimeVNext`, its fields in the order of the Rust struct (matcher.rs:323): each
    `[u8; 32]` and the `[u8; 7]` as their bytes, each unsigned integer as its value, each `i64` as
    the value of its 64 bits. -/
structure Record where
  status : Nat
  bump : Nat
  market : List Nat
  market_incarnation : Nat
  collateral_descriptor : List Nat
  descriptor_hash : List Nat
  last_joint_observation_hash : List Nat
  ordinary_price_revision : Nat
  collateral_price_revision : Nat
  ordinary_observation_slot : Nat
  collateral_observation_slot : Nat
  collateral_p_lo_q64 : Nat
  collateral_p_hi_q64 : Nat
  normalized_cap_quote_e6 : Nat
  represented_funding_revision : Nat
  terminal_h_q64 : Nat
  terminal_p_hi_q64 : Nat
  terminal_transition_nonce : Nat
  runtime_revision : Nat
  ordinary_point_price : Nat
  last_update_slot : Nat
  ordinary_publish_time : Nat
  joint_valid_until_slot : Nat
  depth_quote_e6 : Nat
  inventory_skew_quote_e6 : Nat
  oracle_premium_q32 : Nat
  vol_ema_q32 : Nat
  accepted_mimir_twap_revision : Nat
  accepted_feed_oi_revision : Nat
  execution_guard_level : Nat
  oracle_status : Nat
  accepted_oracle_source : Nat
  parent_lifecycle_mode : Nat
  collateral_provenance_hash : List Nat
  recovery_candidate_joint_observation_hash : List Nat
  recovery_candidate_snapshot_slot : Nat
  recovery_candidate_snapshot_price : Nat
  recovery_candidate_publish_time : Nat
  recovery_candidate_mimir_twap_revision : Nat
  recovery_candidate_mimir_snapshot_revision : Nat
  recovery_candidate_oracle_source : Nat
  recovery_candidate_reserved : List Nat
  single_source_recovery_notional_used : Nat
  recovery_entered_slot : Nat
  recovery_entered_unix_ts : Nat
  deriving DecidableEq

/-- The ranges of the Rust types of the fields: each byte below `2^8`, each `[u8; 32]` 32 bytes,
    the `[u8; 7]` 7 bytes, each integer below 2 to the power of its width. -/
def Fits (r : Record) : Prop :=
  r.status < 2 ^ 8 ∧ r.bump < 2 ^ 8 ∧ Key r.market ∧ r.market_incarnation < 2 ^ 64 ∧
    Key r.collateral_descriptor ∧ Key r.descriptor_hash ∧ Key r.last_joint_observation_hash ∧
    r.ordinary_price_revision < 2 ^ 64 ∧ r.collateral_price_revision < 2 ^ 64 ∧
    r.ordinary_observation_slot < 2 ^ 64 ∧ r.collateral_observation_slot < 2 ^ 64 ∧
    r.collateral_p_lo_q64 < 2 ^ 128 ∧ r.collateral_p_hi_q64 < 2 ^ 128 ∧
    r.normalized_cap_quote_e6 < 2 ^ 64 ∧ r.represented_funding_revision < 2 ^ 64 ∧
    r.terminal_h_q64 < 2 ^ 128 ∧ r.terminal_p_hi_q64 < 2 ^ 128 ∧
    r.terminal_transition_nonce < 2 ^ 64 ∧ r.runtime_revision < 2 ^ 64 ∧
    r.ordinary_point_price < 2 ^ 64 ∧ r.last_update_slot < 2 ^ 64 ∧
    r.ordinary_publish_time < 2 ^ 64 ∧ r.joint_valid_until_slot < 2 ^ 64 ∧
    r.depth_quote_e6 < 2 ^ 64 ∧ r.inventory_skew_quote_e6 < 2 ^ 64 ∧
    r.oracle_premium_q32 < 2 ^ 64 ∧ r.vol_ema_q32 < 2 ^ 64 ∧
    r.accepted_mimir_twap_revision < 2 ^ 64 ∧ r.accepted_feed_oi_revision < 2 ^ 64 ∧
    r.execution_guard_level < 2 ^ 8 ∧ r.oracle_status < 2 ^ 8 ∧
    r.accepted_oracle_source < 2 ^ 8 ∧ r.parent_lifecycle_mode < 2 ^ 8 ∧
    Key r.collateral_provenance_hash ∧ Key r.recovery_candidate_joint_observation_hash ∧
    r.recovery_candidate_snapshot_slot < 2 ^ 64 ∧ r.recovery_candidate_snapshot_price < 2 ^ 64 ∧
    r.recovery_candidate_publish_time < 2 ^ 64 ∧
    r.recovery_candidate_mimir_twap_revision < 2 ^ 64 ∧
    r.recovery_candidate_mimir_snapshot_revision < 2 ^ 64 ∧
    r.recovery_candidate_oracle_source < 2 ^ 8 ∧
    (r.recovery_candidate_reserved.length = 7 ∧ Bytes r.recovery_candidate_reserved) ∧
    r.single_source_recovery_notional_used < 2 ^ 128 ∧ r.recovery_entered_slot < 2 ^ 64 ∧
    r.recovery_entered_unix_ts < 2 ^ 64

/-- `RUNTIME_DISCRIMINATOR`, `b"runclv16"`. -/
def DISC : List Nat := [114, 117, 110, 99, 108, 118, 49, 54]

/-- The 512 bytes `encode` writes (matcher.rs:459-506): it starts from 512 zero bytes and writes the
    discriminator at 0, the version 1 at 8, then each field at its offset, integers little-endian;
    bytes 11..16 and 364..368 stay zero. Offsets: status 9, bump 10, market 16, market_incarnation
    48, collateral_descriptor 56, descriptor_hash 88, last_joint_observation_hash 120,
    ordinary_price_revision 152, collateral_price_revision 160, ordinary_observation_slot 168,
    collateral_observation_slot 176, collateral_p_lo_q64 184, collateral_p_hi_q64 200,
    normalized_cap_quote_e6 216, represented_funding_revision 224, terminal_h_q64 232,
    terminal_p_hi_q64 248, terminal_transition_nonce 264, runtime_revision 272, ordinary_point_price
    280, last_update_slot 288, ordinary_publish_time 296, joint_valid_until_slot 304, depth_quote_e6
    312, inventory_skew_quote_e6 320, oracle_premium_q32 328, vol_ema_q32 336,
    accepted_mimir_twap_revision 344, accepted_feed_oi_revision 352, execution_guard_level 360,
    oracle_status 361, accepted_oracle_source 362, parent_lifecycle_mode 363,
    collateral_provenance_hash 368, recovery_candidate_joint_observation_hash 400,
    recovery_candidate_snapshot_slot 432, recovery_candidate_snapshot_price 440,
    recovery_candidate_publish_time 448, recovery_candidate_mimir_twap_revision 456,
    recovery_candidate_mimir_snapshot_revision 464, recovery_candidate_oracle_source 472,
    recovery_candidate_reserved 473, single_source_recovery_notional_used 480, recovery_entered_slot
    496, recovery_entered_unix_ts 504. -/
def bytes (r : Record) : List Nat :=
  DISC ++ ([1] ++ ([r.status] ++ ([r.bump] ++ (zeros 5 ++ (r.market ++ (
    le 8 r.market_incarnation ++ (r.collateral_descriptor ++ (r.descriptor_hash ++ (
    r.last_joint_observation_hash ++ (le 8 r.ordinary_price_revision ++ (
    le 8 r.collateral_price_revision ++ (le 8 r.ordinary_observation_slot ++ (
    le 8 r.collateral_observation_slot ++ (le 16 r.collateral_p_lo_q64 ++ (
    le 16 r.collateral_p_hi_q64 ++ (le 8 r.normalized_cap_quote_e6 ++ (
    le 8 r.represented_funding_revision ++ (le 16 r.terminal_h_q64 ++ (
    le 16 r.terminal_p_hi_q64 ++ (le 8 r.terminal_transition_nonce ++ (
    le 8 r.runtime_revision ++ (le 8 r.ordinary_point_price ++ (le 8 r.last_update_slot ++ (
    le 8 r.ordinary_publish_time ++ (le 8 r.joint_valid_until_slot ++ (
    le 8 r.depth_quote_e6 ++ (le 8 r.inventory_skew_quote_e6 ++ (
    le 8 r.oracle_premium_q32 ++ (le 8 r.vol_ema_q32 ++ (
    le 8 r.accepted_mimir_twap_revision ++ (le 8 r.accepted_feed_oi_revision ++ (
    [r.execution_guard_level] ++ ([r.oracle_status] ++ ([r.accepted_oracle_source] ++ (
    [r.parent_lifecycle_mode] ++ (zeros 4 ++ (r.collateral_provenance_hash ++ (
    r.recovery_candidate_joint_observation_hash ++ (
    le 8 r.recovery_candidate_snapshot_slot ++ (
    le 8 r.recovery_candidate_snapshot_price ++ (le 8 r.recovery_candidate_publish_time ++ (
    le 8 r.recovery_candidate_mimir_twap_revision ++ (
    le 8 r.recovery_candidate_mimir_snapshot_revision ++ (
    [r.recovery_candidate_oracle_source] ++ (r.recovery_candidate_reserved ++ (
    le 16 r.single_source_recovery_notional_used ++ (le 8 r.recovery_entered_slot ++ (
    le 8 r.recovery_entered_unix_ts))))))))))))))))))))))))))))))))))))))))))))))))

/-- The bytes of the recovery fields, 400..512 of `bytes`: the recovery candidate (joint
    observation hash, snapshot slot and price, publish time, Mimir TWAP and snapshot revisions,
    oracle source, 7 reserved bytes), the single-source recovery notional used, the recovery entry
    slot and unix timestamp. -/
def tail (r : Record) : List Nat :=
  r.recovery_candidate_joint_observation_hash ++ (le 8 r.recovery_candidate_snapshot_slot ++ (
    le 8 r.recovery_candidate_snapshot_price ++ (le 8 r.recovery_candidate_publish_time ++ (
    le 8 r.recovery_candidate_mimir_twap_revision ++ (
    le 8 r.recovery_candidate_mimir_snapshot_revision ++ (
    [r.recovery_candidate_oracle_source] ++ (r.recovery_candidate_reserved ++ (
    le 16 r.single_source_recovery_notional_used ++ (le 8 r.recovery_entered_slot ++ (
    le 8 r.recovery_entered_unix_ts))))))))))

/-- The fields `decode` reads from `b` (matcher.rs:381-426), each at its offset. -/
def fields (b : List Nat) : Record where
  status := (seg b 9 1).headD 0
  bump := (seg b 10 1).headD 0
  market := seg b 16 32
  market_incarnation := leValue (seg b 48 8)
  collateral_descriptor := seg b 56 32
  descriptor_hash := seg b 88 32
  last_joint_observation_hash := seg b 120 32
  ordinary_price_revision := leValue (seg b 152 8)
  collateral_price_revision := leValue (seg b 160 8)
  ordinary_observation_slot := leValue (seg b 168 8)
  collateral_observation_slot := leValue (seg b 176 8)
  collateral_p_lo_q64 := leValue (seg b 184 16)
  collateral_p_hi_q64 := leValue (seg b 200 16)
  normalized_cap_quote_e6 := leValue (seg b 216 8)
  represented_funding_revision := leValue (seg b 224 8)
  terminal_h_q64 := leValue (seg b 232 16)
  terminal_p_hi_q64 := leValue (seg b 248 16)
  terminal_transition_nonce := leValue (seg b 264 8)
  runtime_revision := leValue (seg b 272 8)
  ordinary_point_price := leValue (seg b 280 8)
  last_update_slot := leValue (seg b 288 8)
  ordinary_publish_time := leValue (seg b 296 8)
  joint_valid_until_slot := leValue (seg b 304 8)
  depth_quote_e6 := leValue (seg b 312 8)
  inventory_skew_quote_e6 := leValue (seg b 320 8)
  oracle_premium_q32 := leValue (seg b 328 8)
  vol_ema_q32 := leValue (seg b 336 8)
  accepted_mimir_twap_revision := leValue (seg b 344 8)
  accepted_feed_oi_revision := leValue (seg b 352 8)
  execution_guard_level := (seg b 360 1).headD 0
  oracle_status := (seg b 361 1).headD 0
  accepted_oracle_source := (seg b 362 1).headD 0
  parent_lifecycle_mode := (seg b 363 1).headD 0
  collateral_provenance_hash := seg b 368 32
  recovery_candidate_joint_observation_hash := seg b 400 32
  recovery_candidate_snapshot_slot := leValue (seg b 432 8)
  recovery_candidate_snapshot_price := leValue (seg b 440 8)
  recovery_candidate_publish_time := leValue (seg b 448 8)
  recovery_candidate_mimir_twap_revision := leValue (seg b 456 8)
  recovery_candidate_mimir_snapshot_revision := leValue (seg b 464 8)
  recovery_candidate_oracle_source := (seg b 472 1).headD 0
  recovery_candidate_reserved := seg b 473 7
  single_source_recovery_notional_used := leValue (seg b 480 16)
  recovery_entered_slot := leValue (seg b 496 8)
  recovery_entered_unix_ts := leValue (seg b 504 8)

/-- The checks `header` makes (matcher.rs:741): 512 bytes, the discriminator, the version 1 at
    byte 8, bytes 11..16 zero. -/
def header (b : List Nat) : Bool :=
  b.length == 512 && seg b 0 8 == DISC && seg b 8 1 == [1] && seg b 11 5 == zeros 5

/-- The range checks of `decode` (matcher.rs:428-435): an execution guard level of at most 6, an
    oracle status of at most 4, an accepted oracle source 0 or 2 (`ORACLE_MODEL_MIMIR_ONCHAIN`), a
    parent lifecycle mode of at most 3. -/
def ranges (r : Record) : Bool :=
  decide (r.execution_guard_level ≤ 6) && decide (r.oracle_status ≤ 4) &&
    (r.accepted_oracle_source == 0 || r.accepted_oracle_source == 2) &&
    decide (r.parent_lifecycle_mode ≤ 3)

/-- An `i64` given by the value of its 64 bits is positive: nonzero with the sign bit clear. -/
def pos64 (v : Nat) : Bool := decide (0 < v) && decide (v < 2 ^ 63)

/-- `recovery_canonical` (matcher.rs:438-448): a nonzero joint observation hash, nonzero snapshot
    slot and price, a positive publish time, nonzero Mimir TWAP and snapshot revisions, the oracle
    source 2 (`ORACLE_MODEL_MIMIR_ONCHAIN`), 7 zero reserved bytes, a nonzero single-source recovery
    notional, a nonzero entry slot and a positive entry timestamp. -/
def canonical (r : Record) : Bool :=
  r.recovery_candidate_joint_observation_hash != zeros 32 &&
    r.recovery_candidate_snapshot_slot != 0 && r.recovery_candidate_snapshot_price != 0 &&
    pos64 r.recovery_candidate_publish_time && r.recovery_candidate_mimir_twap_revision != 0 &&
    r.recovery_candidate_mimir_snapshot_revision != 0 && r.recovery_candidate_oracle_source == 2 &&
    r.recovery_candidate_reserved == zeros 7 && r.single_source_recovery_notional_used != 0 &&
    r.recovery_entered_slot != 0 && pos64 r.recovery_entered_unix_ts

/-- The recovery check of `decode` (matcher.rs:449-453), `tailZero` saying whether bytes 400..512
    are all zero: with oracle status 4 (recovery), an execution guard level 4 and a canonical
    recovery candidate; with another status, bytes 400..512 all zero. -/
def recovery (r : Record) (tailZero : Bool) : Bool :=
  if r.oracle_status = 4 then r.execution_guard_level == 4 && canonical r else tailZero

/-- A record `decode` accepts: the range checks and the recovery check on its own bytes 400..512. -/
def valid (r : Record) : Bool := ranges r && recovery r (tail r == zeros 112)

/-- `decode` (matcher.rs:376), in the order of its checks: the length (`VNextAccountLength`), the
    discriminator (`VNextAccountDiscriminator`), the version byte (`VNextAccountVersion`), bytes
    11..16, bytes 364..368, the range checks, the recovery check (each `VNextAccountReserved`);
    otherwise the fields read. -/
def decode (b : List Nat) : Except Nat Record :=
  if b.length ≠ 512 then .error VNEXT_ACCOUNT_LENGTH
  else if seg b 0 8 ≠ DISC then .error VNEXT_ACCOUNT_DISCRIMINATOR
  else if seg b 8 1 ≠ [1] then .error VNEXT_ACCOUNT_VERSION
  else if seg b 11 5 ≠ zeros 5 then .error VNEXT_ACCOUNT_RESERVED
  else if seg b 364 4 ≠ zeros 4 then .error VNEXT_ACCOUNT_RESERVED
  else if ranges (fields b) = false then .error VNEXT_ACCOUNT_RESERVED
  else if recovery (fields b) (seg b 400 112 == zeros 112) = false
      then .error VNEXT_ACCOUNT_RESERVED
  else .ok (fields b)

end Spec.RuntimeCodec
