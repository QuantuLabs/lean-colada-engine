/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes

/-!
# Hand specification of the cross bucket record of `state/cross.rs`

Hand specification of the cross bucket record of `state/cross.rs` (`CrossBucketVNext`, 256 bytes),
programs/engine at the program candidate d8a4d29f: the record, with each `[u8; 32]` as its 32
bytes and each integer as its value, the 256 bytes `encode` writes (cross.rs:69), and what `encode`
and `decode` (cross.rs:99) return. Plain Lean; nothing here is extracted.

A hand-written model: `Interface.CrossBucketCodec` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace Spec.CrossBucketCodec
open Spec.CodecBytes

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- A `CrossBucketVNext`: each `[u8; 32]` as its 32 bytes, each integer as its value. -/
structure Record where
  bump : Nat
  collateral_decimals : Nat
  mint_shape : Nat
  trader_root : List Nat
  owner : List Nat
  collateral_mint : List Nat
  token_program : List Nat
  vault : List Nat
  free_atoms : Nat
  deployed_basis_atoms : Nat
  sequence : Nat
  revision : Nat
  deriving DecidableEq

/-- The ranges of the Rust types of the fields: three `u8`, five `[u8; 32]`, four `u64`. -/
def Fits (r : Record) : Prop :=
  r.bump < 256 ∧ r.collateral_decimals < 256 ∧ r.mint_shape < 256 ∧ Key r.trader_root ∧
    Key r.owner ∧ Key r.collateral_mint ∧ Key r.token_program ∧ Key r.vault ∧
    r.free_atoms < 2 ^ 64 ∧ r.deployed_basis_atoms < 2 ^ 64 ∧ r.sequence < 2 ^ 64 ∧
    r.revision < 2 ^ 64

/-- `b"xcrsbv10"`. -/
def MAGIC : List Nat := [120, 99, 114, 115, 98, 118, 49, 48]

/-- The check of `encode` (cross.rs:70-77): the collateral decimals are in 6..=9, the mint shape is
    in 1..=3, and the trader root, the owner, the collateral mint, the token program and the vault
    are not 32 zero bytes. -/
def valid (r : Record) : Bool :=
  decide (6 ≤ r.collateral_decimals ∧ r.collateral_decimals ≤ 9) &&
    decide (1 ≤ r.mint_shape ∧ r.mint_shape ≤ 3) && r.trader_root != zeros 32 &&
    r.owner != zeros 32 && r.collateral_mint != zeros 32 && r.token_program != zeros 32 &&
    r.vault != zeros 32

/-- The 256 bytes `encode` writes (cross.rs:81-94): the magic, the version 1, the bump, the
    collateral decimals, the mint shape, 4 zero bytes, the keys at offsets 16, 48, 80, 112 and 144,
    the integers little-endian at 176, 184, 192 and 200, and 48 zero bytes. -/
def bytes (r : Record) : List Nat :=
  MAGIC ++ [1, r.bump, r.collateral_decimals, r.mint_shape] ++ zeros 4 ++ r.trader_root ++
    r.owner ++ r.collateral_mint ++ r.token_program ++ r.vault ++ le 8 r.free_atoms ++
    le 8 r.deployed_basis_atoms ++ le 8 r.sequence ++ le 8 r.revision ++ zeros 48

/-- `encode`: the bytes of a record that passes the check, `InvalidAccountData` otherwise. -/
def encode (r : Record) : Except Nat (List Nat) :=
  if valid r then .ok (bytes r) else .error INVALID_ACCOUNT_DATA

/-- The fields `decode` reads from `b` (cross.rs:108-121), each at its offset. -/
def fields (b : List Nat) : Record where
  bump := (seg b 9 1).headD 0
  collateral_decimals := (seg b 10 1).headD 0
  mint_shape := (seg b 11 1).headD 0
  trader_root := seg b 16 32
  owner := seg b 48 32
  collateral_mint := seg b 80 32
  token_program := seg b 112 32
  vault := seg b 144 32
  free_atoms := leValue (seg b 176 8)
  deployed_basis_atoms := leValue (seg b 184 8)
  sequence := leValue (seg b 192 8)
  revision := leValue (seg b 200 8)

/-- The checks `decode` makes before it reads the fields (cross.rs:100-104): 256 bytes, the magic,
    the version 1, bytes 12..16 and 208..256 zero. -/
def header (b : List Nat) : Bool :=
  b.length == 256 && seg b 0 8 == MAGIC && seg b 8 1 == [1] && seg b 12 4 == zeros 4 &&
    seg b 208 48 == zeros 48

/-- `decode`: the fields of bytes that pass the checks and whose fields pass the check of `encode`
    (cross.rs:122), `InvalidAccountData` otherwise. -/
def decode (b : List Nat) : Except Nat Record :=
  if header b && valid (fields b) then .ok (fields b) else .error INVALID_ACCOUNT_DATA

end Spec.CrossBucketCodec
