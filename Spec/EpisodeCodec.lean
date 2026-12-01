/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes

/-!
# Hand specification of the episode record of `state/episode.rs`

Hand specification of the episode record of `state/episode.rs` (`VNextEpisodeCarry`, 256 bytes),
programs/engine at the program candidate d8a4d29f: the record, with each `[u8; 32]` as its 32
bytes, each unsigned integer as its value and each `i64` as the value of its 64 bits (two's
complement); the 256 bytes `encode` writes (episode.rs:38), and what `encode`, `decode`
(episode.rs:84) and `net_pnl_quote_e6` (episode.rs:118) return. Plain Lean; nothing here is
extracted.

A hand-written model: `Interface.EpisodeCodec` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace Spec.EpisodeCodec
open Spec.CodecBytes

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- A `VNextEpisodeCarry`: each `[u8; 32]` as its 32 bytes, each unsigned integer as its value,
    `opened_unix_ts` and `sealed_unix_ts` (`i64`) as the value of their 64 bits. -/
structure Record where
  status : Nat
  bump : Nat
  flags : Nat
  trader_asset : List Nat
  trader_root : List Nat
  position : List Nat
  market : List Nat
  market_incarnation : Nat
  position_epoch : Nat
  opened_slot : Nat
  opened_unix_ts : Nat
  sealed_slot : Nat
  sealed_unix_ts : Nat
  basis_quote_e6 : Nat
  gross_credit_quote_e6 : Nat
  loss_quote_e6 : Nat
  fee_quote_e6 : Nat
  final_nonce : Nat
  deriving DecidableEq

/-- The ranges of the Rust types of the fields: three `u8`, four `[u8; 32]`, eleven 64-bit
    integers. -/
def Fits (r : Record) : Prop :=
  r.status < 256 ∧ r.bump < 256 ∧ r.flags < 256 ∧ Key r.trader_asset ∧ Key r.trader_root ∧
    Key r.position ∧ Key r.market ∧ r.market_incarnation < 2 ^ 64 ∧ r.position_epoch < 2 ^ 64 ∧
    r.opened_slot < 2 ^ 64 ∧ r.opened_unix_ts < 2 ^ 64 ∧ r.sealed_slot < 2 ^ 64 ∧
    r.sealed_unix_ts < 2 ^ 64 ∧ r.basis_quote_e6 < 2 ^ 64 ∧ r.gross_credit_quote_e6 < 2 ^ 64 ∧
    r.loss_quote_e6 < 2 ^ 64 ∧ r.fee_quote_e6 < 2 ^ 64 ∧ r.final_nonce < 2 ^ 64

/-- `b"vnepis01"`. -/
def MAGIC : List Nat := [118, 110, 101, 112, 105, 115, 48, 49]

/-- The checks of `encode` (episode.rs:39-56): the status is `ARMED` (1), `SEALED` (2) or
    `PUBLISHED` (3); the flags have no bit outside `LIQUIDATED` (1), `ADVERSE_MISSING_CLOSE` (2)
    and `VOID_TERMINAL` (4), that is, they are below 8; an armed episode has a sealed slot, a
    sealed timestamp and a final nonce of 0. -/
def valid (r : Record) : Bool :=
  (r.status == 1 || r.status == 2 || r.status == 3) && decide (r.flags < 8) &&
    (r.status != 1 || (r.sealed_slot == 0 && r.sealed_unix_ts == 0 && r.final_nonce == 0))

/-- The 256 bytes `encode` writes (episode.rs:57-79): the magic, the version 1, the status, the
    bump and the flags, 4 zero bytes, the four keys at offsets 16, 48, 80 and 112, the eleven
    64-bit fields at offsets 144 to 224 (little-endian), and 24 zero bytes. -/
def bytes (r : Record) : List Nat :=
  MAGIC ++ [1, r.status, r.bump, r.flags] ++ zeros 4 ++ r.trader_asset ++ r.trader_root ++
    r.position ++ r.market ++ le 8 r.market_incarnation ++ le 8 r.position_epoch ++
    le 8 r.opened_slot ++ le 8 r.opened_unix_ts ++ le 8 r.sealed_slot ++ le 8 r.sealed_unix_ts ++
    le 8 r.basis_quote_e6 ++ le 8 r.gross_credit_quote_e6 ++ le 8 r.loss_quote_e6 ++
    le 8 r.fee_quote_e6 ++ le 8 r.final_nonce ++ zeros 24

/-- `encode`: the bytes of a record that passes the checks, `InvalidAccountData` otherwise. -/
def encode (r : Record) : Except Nat (List Nat) :=
  if valid r then .ok (bytes r) else .error INVALID_ACCOUNT_DATA

/-- The fields `decode` reads from `b` (episode.rs:93-111), each at its offset. -/
def fields (b : List Nat) : Record where
  status := (seg b 9 1).headD 0
  bump := (seg b 10 1).headD 0
  flags := (seg b 11 1).headD 0
  trader_asset := seg b 16 32
  trader_root := seg b 48 32
  position := seg b 80 32
  market := seg b 112 32
  market_incarnation := leValue (seg b 144 8)
  position_epoch := leValue (seg b 152 8)
  opened_slot := leValue (seg b 160 8)
  opened_unix_ts := leValue (seg b 168 8)
  sealed_slot := leValue (seg b 176 8)
  sealed_unix_ts := leValue (seg b 184 8)
  basis_quote_e6 := leValue (seg b 192 8)
  gross_credit_quote_e6 := leValue (seg b 200 8)
  loss_quote_e6 := leValue (seg b 208 8)
  fee_quote_e6 := leValue (seg b 216 8)
  final_nonce := leValue (seg b 224 8)

/-- The checks `decode` makes before it reads the fields (episode.rs:85-91): 256 bytes, the magic,
    the version 1, bytes 12..16 and 232..256 zero. -/
def header (b : List Nat) : Bool :=
  b.length == 256 && seg b 0 8 == MAGIC && seg b 8 1 == [1] && seg b 12 4 == zeros 4 &&
    seg b 232 24 == zeros 24

/-- `decode`: the fields of bytes that pass the checks and whose fields pass the checks of
    `encode` (episode.rs:112), `InvalidAccountData` otherwise. -/
def decode (b : List Nat) : Except Nat Record :=
  if header b && valid (fields b) then .ok (fields b) else .error INVALID_ACCOUNT_DATA

/-- `net_pnl_quote_e6` (episode.rs:118): the gross credit minus the loss minus the fee, as an
    integer. On 64-bit fields no step leaves the `i128` range, so the function never refuses. -/
def netPnl (r : Record) : Int :=
  (r.gross_credit_quote_e6 : Int) - r.loss_quote_e6 - r.fee_quote_e6

end Spec.EpisodeCodec
