/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes

/-!
# Hand specification of the close reward record of `state/reward.rs`

Hand specification of the close reward record of `state/reward.rs` (`CloseRewardVNext`, 192
bytes), programs/engine at the program candidate d8a4d29f: the record, with each `[u8; 32]` as its
32 bytes and each integer as its value, the 192 bytes `encode` writes (reward.rs:30), and what
`encode` and `decode` (reward.rs:56) return. Plain Lean; nothing here is extracted.

A hand-written model: `Interface.RewardCodec` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace Spec.RewardCodec
open Spec.CodecBytes

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- A `CloseRewardVNext`: each `[u8; 32]` as its 32 bytes, each integer as its value. -/
structure Record where
  bump : Nat
  beneficiary : List Nat
  market : List Nat
  market_incarnation : Nat
  collateral_descriptor : List Nat
  descriptor_hash : List Nat
  liquidation_atoms : Nat
  settlement_atoms : Nat
  reward_revision : Nat
  paid_nonce : Nat
  settlement_epoch : Nat
  deriving DecidableEq

/-- The ranges of the Rust types of the fields: a `u8`, four `[u8; 32]`, five `u64`, a `u32`. -/
def Fits (r : Record) : Prop :=
  r.bump < 256 ∧ Key r.beneficiary ∧ Key r.market ∧ r.market_incarnation < 2 ^ 64 ∧
    Key r.collateral_descriptor ∧ Key r.descriptor_hash ∧ r.liquidation_atoms < 2 ^ 64 ∧
    r.settlement_atoms < 2 ^ 64 ∧ r.reward_revision < 2 ^ 64 ∧ r.paid_nonce < 2 ^ 64 ∧
    r.settlement_epoch < 2 ^ 32

/-- `b"clsrwrd1"`. -/
def MAGIC : List Nat := [99, 108, 115, 114, 119, 114, 100, 49]

/-- The check of `encode` (reward.rs:31-37): the beneficiary, the market, the collateral descriptor
    and the descriptor hash are not 32 zero bytes. -/
def valid (r : Record) : Bool :=
  r.beneficiary != zeros 32 && r.market != zeros 32 && r.collateral_descriptor != zeros 32 &&
    r.descriptor_hash != zeros 32

/-- The 192 bytes `encode` writes (reward.rs:38-51): the magic, the version 1, the bump, 6 zero
    bytes, the fields at offsets 16, 48, 80, 88, 120, 152, 160, 168, 176 and 184 (integers
    little-endian), and 4 zero bytes. -/
def bytes (r : Record) : List Nat :=
  MAGIC ++ [1, r.bump] ++ zeros 6 ++ r.beneficiary ++ r.market ++ le 8 r.market_incarnation ++
    r.collateral_descriptor ++ r.descriptor_hash ++ le 8 r.liquidation_atoms ++
    le 8 r.settlement_atoms ++ le 8 r.reward_revision ++ le 8 r.paid_nonce ++
    le 4 r.settlement_epoch ++ zeros 4

/-- `encode`: the bytes of a record that passes the check, `InvalidAccountData` otherwise. -/
def encode (r : Record) : Except Nat (List Nat) :=
  if valid r then .ok (bytes r) else .error INVALID_ACCOUNT_DATA

/-- The fields `decode` reads from `b` (reward.rs:64-77), each at its offset. -/
def fields (b : List Nat) : Record where
  bump := (seg b 9 1).headD 0
  beneficiary := seg b 16 32
  market := seg b 48 32
  market_incarnation := leValue (seg b 80 8)
  collateral_descriptor := seg b 88 32
  descriptor_hash := seg b 120 32
  liquidation_atoms := leValue (seg b 152 8)
  settlement_atoms := leValue (seg b 160 8)
  reward_revision := leValue (seg b 168 8)
  paid_nonce := leValue (seg b 176 8)
  settlement_epoch := leValue (seg b 184 4)

/-- The checks `decode` makes before it reads the fields (reward.rs:57-63): 192 bytes, the magic,
    the version 1, bytes 10..16 and 188..192 zero. -/
def header (b : List Nat) : Bool :=
  b.length == 192 && seg b 0 8 == MAGIC && seg b 8 1 == [1] && seg b 10 6 == zeros 6 &&
    seg b 188 4 == zeros 4

/-- `decode`: the fields of bytes that pass the checks and whose fields pass the check of `encode`
    (reward.rs:78), `InvalidAccountData` otherwise. -/
def decode (b : List Nat) : Except Nat Record :=
  if header b && valid (fields b) then .ok (fields b) else .error INVALID_ACCOUNT_DATA

end Spec.RewardCodec
