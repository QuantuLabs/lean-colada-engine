/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes

/-!
# Hand specification of the cross allocation record of `state/cross.rs`

Hand specification of the cross allocation record of `state/cross.rs` (`CrossAllocationVNext`,
320 bytes), programs/engine at the program candidate d8a4d29f: the record, with its status as
the `u8` discriminant of `CrossAllocationStatusVNext` (Ready 0, Active 1, PendingReturn 2,
Swept 3, Reserved 4), each `[u8; 32]` as its 32 bytes and each integer as its value, the 320
bytes `encode` writes (cross.rs:129), and what `encode` and `decode` (cross.rs:178) return.
Plain Lean; nothing here is extracted.

A hand-written model: `Interface.CrossAllocationCodec` states the equality of the extracted
functions with it.
-/

@[expose] public section

namespace Spec.CrossAllocationCodec
open Spec.CodecBytes

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- A `CrossAllocationVNext`: the status as its discriminant, each `[u8; 32]` as its 32 bytes,
    each integer as its value. -/
structure Record where
  status : Nat
  bump : Nat
  cross_bucket : List Nat
  position : List Nat
  cross_subbucket : List Nat
  market : List Nat
  market_incarnation : Nat
  collateral_descriptor : List Nat
  descriptor_hash : List Nat
  funded_basis_atoms : Nat
  required_margin_atoms : Nat
  returnable_atoms : Nat
  revision : Nat
  deriving DecidableEq

/-- The ranges of the Rust types of the fields: a status (5 variants), a `u8`, four `[u8; 32]`, a
    `u64`, two `[u8; 32]`, four `u64`. -/
def Fits (r : Record) : Prop :=
  r.status < 5 ∧ r.bump < 256 ∧ Key r.cross_bucket ∧ Key r.position ∧ Key r.cross_subbucket ∧
    Key r.market ∧ r.market_incarnation < 2 ^ 64 ∧ Key r.collateral_descriptor ∧
    Key r.descriptor_hash ∧ r.funded_basis_atoms < 2 ^ 64 ∧ r.required_margin_atoms < 2 ^ 64 ∧
    r.returnable_atoms < 2 ^ 64 ∧ r.revision < 2 ^ 64

/-- `b"xcrsav10"`. -/
def MAGIC : List Nat := [120, 99, 114, 115, 97, 118, 49, 48]

/-- The amounts each status refuses (cross.rs:136-154), in the order of the Rust: Ready (0) with
    any of funded, required margin or returnable atoms not zero; Active (1) with funded or
    required margin zero or returnable not zero; Reserved (4) with funded or required margin zero,
    required margin above funded, or returnable not zero; PendingReturn (2) with funded zero;
    Swept (3) with any of the three not zero. -/
def statusRefused (r : Record) : Bool :=
  (r.status == 0 && (r.funded_basis_atoms != 0 || r.required_margin_atoms != 0 ||
      r.returnable_atoms != 0)) ||
    (r.status == 1 && (r.funded_basis_atoms == 0 || r.required_margin_atoms == 0 ||
      r.returnable_atoms != 0)) ||
    (r.status == 4 && (r.funded_basis_atoms == 0 || r.required_margin_atoms == 0 ||
      decide (r.funded_basis_atoms < r.required_margin_atoms) || r.returnable_atoms != 0)) ||
    (r.status == 2 && r.funded_basis_atoms == 0) ||
    (r.status == 3 && (r.funded_basis_atoms != 0 || r.required_margin_atoms != 0 ||
      r.returnable_atoms != 0))

/-- The check of `encode` (cross.rs:130-154): the cross bucket, the position, the cross
    sub-bucket, the market, the collateral descriptor and the descriptor hash are not 32 zero
    bytes, and the status does not refuse the amounts. -/
def valid (r : Record) : Bool :=
  r.cross_bucket != zeros 32 && r.position != zeros 32 && r.cross_subbucket != zeros 32 &&
    r.market != zeros 32 && r.collateral_descriptor != zeros 32 &&
    r.descriptor_hash != zeros 32 && !statusRefused r

/-- The 320 bytes `encode` writes (cross.rs:159-173): the magic, the version 1, the status, the
    bump, 5 zero bytes, the fields at offsets 16, 48, 80, 112, 144, 152, 184, 216, 224, 232 and
    240 (integers little-endian), and 72 zero bytes. -/
def bytes (r : Record) : List Nat :=
  MAGIC ++ [1, r.status, r.bump] ++ zeros 5 ++ r.cross_bucket ++ r.position ++
    r.cross_subbucket ++ r.market ++ le 8 r.market_incarnation ++ r.collateral_descriptor ++
    r.descriptor_hash ++ le 8 r.funded_basis_atoms ++ le 8 r.required_margin_atoms ++
    le 8 r.returnable_atoms ++ le 8 r.revision ++ zeros 72

/-- `encode`: the bytes of a record that passes the check, `InvalidAccountData` otherwise. -/
def encode (r : Record) : Except Nat (List Nat) :=
  if valid r then .ok (bytes r) else .error INVALID_ACCOUNT_DATA

/-- The fields `decode` reads from `b` (cross.rs:187-201), each at its offset. -/
def fields (b : List Nat) : Record where
  status := (seg b 9 1).headD 0
  bump := (seg b 10 1).headD 0
  cross_bucket := seg b 16 32
  position := seg b 48 32
  cross_subbucket := seg b 80 32
  market := seg b 112 32
  market_incarnation := leValue (seg b 144 8)
  collateral_descriptor := seg b 152 32
  descriptor_hash := seg b 184 32
  funded_basis_atoms := leValue (seg b 216 8)
  required_margin_atoms := leValue (seg b 224 8)
  returnable_atoms := leValue (seg b 232 8)
  revision := leValue (seg b 240 8)

/-- The checks `decode` makes besides the check of `encode` (cross.rs:179-183 and the status read
    at cross.rs:188): 320 bytes, the magic, the version 1, bytes 11..16 and 248..320 zero, and a
    status byte below 5. -/
def header (b : List Nat) : Bool :=
  b.length == 320 && seg b 0 8 == MAGIC && seg b 8 1 == [1] && seg b 11 5 == zeros 5 &&
    seg b 248 72 == zeros 72 && decide ((seg b 9 1).headD 0 < 5)

/-- `decode`: the fields of bytes that pass the checks and whose fields pass the check of `encode`
    (cross.rs:202), `InvalidAccountData` otherwise. -/
def decode (b : List Nat) : Except Nat Record :=
  if header b && valid (fields b) then .ok (fields b) else .error INVALID_ACCOUNT_DATA

end Spec.CrossAllocationCodec
