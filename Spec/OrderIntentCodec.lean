/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes

/-!
# Hand specification of the order intent record of `state/orders.rs`

Hand specification of the order intent record of `state/orders.rs` (`OrderIntentVNext`, 640
bytes), programs/engine at the program candidate d8a4d29f: the record, with each `[u8; 32]` as its
32 bytes, each unsigned integer as its value and each `i64` as its signed value, the 640 bytes
`encode` writes (orders.rs:209), and what `encode` and `decode` (orders.rs:314) return. Also the
64-bit two's complement reading of an `i64`, used by the writers `put_i64` (orders.rs:398) and
the readers `get_i64` (orders.rs:426). Plain Lean; nothing here is extracted.

A hand-written model: `Interface.OrderIntentCodec` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace Spec.OrderIntentCodec
open Spec.CodecBytes

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The range of `i64`: from `-2^63` to `2^63 - 1`. -/
def I64 (v : Int) : Prop := -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- The 64 bits of an `i64` (two's complement), read as an unsigned number: `v` from 0, `v + 2^64`
    below 0. `i64::to_le_bytes v` is the 8 little-endian bytes of this number. -/
def i64Bits (v : Int) : Nat := if v < 0 then (v + 2 ^ 64).toNat else v.toNat

/-- The `i64` of 64 bits read as an unsigned number `n` (two's complement): `n` below `2^63`,
    `n - 2^64` from `2^63`. `i64::from_le_bytes` of 8 bytes is this of their little-endian value. -/
def i64Of (n : Nat) : Int := if n < 2 ^ 63 then n else n - 2 ^ 64

/-- An `OrderIntentVNext`: each `[u8; 32]` as its 32 bytes, each unsigned integer as its value,
    each `i64` as its signed value. -/
structure Record where
  bump : Nat
  kind : Nat
  side : Nat
  status : Nat
  trigger_basis : Nat
  flags : Nat
  market : List Nat
  market_incarnation : Nat
  trader_root : List Nat
  position : List Nat
  index : List Nat
  frontier : List Nat
  trading_session : List Nat
  authorization_lane : List Nat
  extension : List Nat
  prev : List Nat
  next : List Nat
  sibling : List Nat
  descriptor_hash : List Nat
  nonce : Nat
  parent_nonce : Nat
  oco_group_id : Nat
  authority_epoch : Nat
  position_epoch : Nat
  lane_sequence : Nat
  expiry_slot : Nat
  expiry_unix_ts : Int
  reserved_atoms : Nat
  limit_price : Nat
  trigger_price : Nat
  min_execution_price : Nat
  max_execution_price : Nat
  signed_size_quote_e6 : Int
  max_close_size_quote_e6 : Nat
  initial_margin_bps : Nat
  lane_id : Nat
  max_slippage_bps : Nat
  revision : Nat
  created_slot : Nat
  created_unix_ts : Int
  conversion_feed_id : List Nat
  max_live_risk_quote_e6 : Nat
  max_pool_fee_quote_e6 : Nat

/-- The ranges of the Rust types of the fields: six `u8`, `[u8; 32]`, `u64`, eleven `[u8; 32]`,
    seven `u64`, `i64`, five `u64`, `i64`, `u64`, three `u16`, two `u64`, `i64`, `[u8; 32]`, two
    `u64`. -/
structure Fits (r : Record) : Prop where
  bump : r.bump < 256
  kind : r.kind < 256
  side : r.side < 256
  status : r.status < 256
  trigger_basis : r.trigger_basis < 256
  flags : r.flags < 256
  market : Key r.market
  market_incarnation : r.market_incarnation < 2 ^ 64
  trader_root : Key r.trader_root
  position : Key r.position
  index : Key r.index
  frontier : Key r.frontier
  trading_session : Key r.trading_session
  authorization_lane : Key r.authorization_lane
  extension : Key r.extension
  prev : Key r.prev
  next : Key r.next
  sibling : Key r.sibling
  descriptor_hash : Key r.descriptor_hash
  nonce : r.nonce < 2 ^ 64
  parent_nonce : r.parent_nonce < 2 ^ 64
  oco_group_id : r.oco_group_id < 2 ^ 64
  authority_epoch : r.authority_epoch < 2 ^ 64
  position_epoch : r.position_epoch < 2 ^ 64
  lane_sequence : r.lane_sequence < 2 ^ 64
  expiry_slot : r.expiry_slot < 2 ^ 64
  expiry_unix_ts : I64 r.expiry_unix_ts
  reserved_atoms : r.reserved_atoms < 2 ^ 64
  limit_price : r.limit_price < 2 ^ 64
  trigger_price : r.trigger_price < 2 ^ 64
  min_execution_price : r.min_execution_price < 2 ^ 64
  max_execution_price : r.max_execution_price < 2 ^ 64
  signed_size_quote_e6 : I64 r.signed_size_quote_e6
  max_close_size_quote_e6 : r.max_close_size_quote_e6 < 2 ^ 64
  initial_margin_bps : r.initial_margin_bps < 2 ^ 16
  lane_id : r.lane_id < 2 ^ 16
  max_slippage_bps : r.max_slippage_bps < 2 ^ 16
  revision : r.revision < 2 ^ 64
  created_slot : r.created_slot < 2 ^ 64
  created_unix_ts : I64 r.created_unix_ts
  conversion_feed_id : Key r.conversion_feed_id
  max_live_risk_quote_e6 : r.max_live_risk_quote_e6 < 2 ^ 64
  max_pool_fee_quote_e6 : r.max_pool_fee_quote_e6 < 2 ^ 64

/-- `b"orderv1_"`. -/
def MAGIC : List Nat := [111, 114, 100, 101, 114, 118, 49, 95]

/-- The first check of `encode` (orders.rs:210-239), in the order of the Rust: the kind is 1, 2
    or 3 (limit open, stop close, take-profit close); the side is 1 or 2 (long, short); the status
    is one of 1 to 8; the market, the trader root, the position, the index, the frontier and the
    descriptor hash are not 32 zero bytes; the nonce, the expiry slot and the revision are not 0;
    the expiry time is above 0; `flags & !1 == 0`, that is the flags are 0 or 1; and the flags are
    0 exactly when the extension is 32 zero bytes. -/
def fieldsOk (r : Record) : Bool :=
  (r.kind == 1 || r.kind == 2 || r.kind == 3) && (r.side == 1 || r.side == 2) &&
    decide (1 ≤ r.status ∧ r.status ≤ 8) && r.market != zeros 32 && r.trader_root != zeros 32 &&
    r.position != zeros 32 && r.index != zeros 32 && r.frontier != zeros 32 &&
    r.descriptor_hash != zeros 32 && r.nonce != 0 && r.expiry_slot != 0 &&
    decide (0 < r.expiry_unix_ts) && r.revision != 0 && decide (r.flags < 2) &&
    ((r.flags == 0) == (r.extension == zeros 32))

/-- The nonce check of `encode` (orders.rs:240-245): a limit open order (kind 1) refuses a nonce
    with the bit `2^63` set (`ORDER_CLOSE_NONCE_DOMAIN`), a close order refuses a nonce without
    it; for a `u64` the bit is set exactly when the nonce is at least `2^63`. -/
def nonceRefused (r : Record) : Bool :=
  (r.kind == 1 && decide (2 ^ 63 ≤ r.nonce)) || (r.kind != 1 && decide (r.nonce < 2 ^ 63))

/-- The reservation check of `encode` (orders.rs:246-254): a limit open order refuses when
    "the status is 1 (reserved)" differs from "the reserved atoms, the limit price and the signed
    size are not 0 and the signed size is not `i64::MIN`". -/
def reservationRefused (r : Record) : Bool :=
  r.kind == 1 && ((r.status == 1) != (r.reserved_atoms != 0 && r.limit_price != 0 &&
    r.signed_size_quote_e6 != 0 && r.signed_size_quote_e6 != -2 ^ 63))

/-- The trigger check of `encode` (orders.rs:255-263): a close order (kind not 1) refuses a
    trigger basis other than 1 (oracle mark), a zero trigger price, a zero maximum close size, a
    zero minimum execution price, or a maximum execution price below the minimum. -/
def triggerRefused (r : Record) : Bool :=
  r.kind != 1 && (r.trigger_basis != 1 || r.trigger_price == 0 || r.max_close_size_quote_e6 == 0 ||
    r.min_execution_price == 0 || decide (r.max_execution_price < r.min_execution_price))

/-- The check of `encode` (orders.rs:210-263): the four checks, in the order of the Rust. -/
def valid (r : Record) : Bool :=
  fieldsOk r && !nonceRefused r && !reservationRefused r && !triggerRefused r

/-- The 640 bytes `encode` writes (orders.rs:264-310): the magic, the version 1, the bump, the
    kind, the side, the status, the trigger basis, the flags, a zero byte, the fields at offsets 16
    to 600 (integers little-endian, each `i64` as its 64 bits), two zero bytes at 534, and 32 zero
    bytes at 608. -/
def bytes (r : Record) : List Nat :=
  MAGIC ++ [1, r.bump, r.kind, r.side, r.status, r.trigger_basis, r.flags, 0] ++ r.market ++
    le 8 r.market_incarnation ++ r.trader_root ++ r.position ++ r.index ++ r.frontier ++
    r.trading_session ++ r.authorization_lane ++ r.extension ++ r.prev ++ r.next ++ r.sibling ++
    r.descriptor_hash ++ le 8 r.nonce ++ le 8 r.parent_nonce ++ le 8 r.oco_group_id ++
    le 8 r.authority_epoch ++ le 8 r.position_epoch ++ le 8 r.lane_sequence ++
    le 8 r.expiry_slot ++ le 8 (i64Bits r.expiry_unix_ts) ++ le 8 r.reserved_atoms ++
    le 8 r.limit_price ++ le 8 r.trigger_price ++ le 8 r.min_execution_price ++
    le 8 r.max_execution_price ++ le 8 (i64Bits r.signed_size_quote_e6) ++
    le 8 r.max_close_size_quote_e6 ++ le 2 r.initial_margin_bps ++ le 2 r.lane_id ++
    le 2 r.max_slippage_bps ++ zeros 2 ++ le 8 r.revision ++ le 8 r.created_slot ++
    le 8 (i64Bits r.created_unix_ts) ++ r.conversion_feed_id ++ le 8 r.max_live_risk_quote_e6 ++
    le 8 r.max_pool_fee_quote_e6 ++ zeros 32

/-- `encode`: the bytes of a record that passes the check, `InvalidAccountData` otherwise. -/
def encode (r : Record) : Except Nat (List Nat) :=
  if valid r then .ok (bytes r) else .error INVALID_ACCOUNT_DATA

/-- The fields `decode` reads from `b` (orders.rs:321-365), each at its offset. -/
def fields (b : List Nat) : Record where
  bump := (seg b 9 1).headD 0
  kind := (seg b 10 1).headD 0
  side := (seg b 11 1).headD 0
  status := (seg b 12 1).headD 0
  trigger_basis := (seg b 13 1).headD 0
  flags := (seg b 14 1).headD 0
  market := seg b 16 32
  market_incarnation := leValue (seg b 48 8)
  trader_root := seg b 56 32
  position := seg b 88 32
  index := seg b 120 32
  frontier := seg b 152 32
  trading_session := seg b 184 32
  authorization_lane := seg b 216 32
  extension := seg b 248 32
  prev := seg b 280 32
  next := seg b 312 32
  sibling := seg b 344 32
  descriptor_hash := seg b 376 32
  nonce := leValue (seg b 408 8)
  parent_nonce := leValue (seg b 416 8)
  oco_group_id := leValue (seg b 424 8)
  authority_epoch := leValue (seg b 432 8)
  position_epoch := leValue (seg b 440 8)
  lane_sequence := leValue (seg b 448 8)
  expiry_slot := leValue (seg b 456 8)
  expiry_unix_ts := i64Of (leValue (seg b 464 8))
  reserved_atoms := leValue (seg b 472 8)
  limit_price := leValue (seg b 480 8)
  trigger_price := leValue (seg b 488 8)
  min_execution_price := leValue (seg b 496 8)
  max_execution_price := leValue (seg b 504 8)
  signed_size_quote_e6 := i64Of (leValue (seg b 512 8))
  max_close_size_quote_e6 := leValue (seg b 520 8)
  initial_margin_bps := leValue (seg b 528 2)
  lane_id := leValue (seg b 530 2)
  max_slippage_bps := leValue (seg b 532 2)
  revision := leValue (seg b 536 8)
  created_slot := leValue (seg b 544 8)
  created_unix_ts := i64Of (leValue (seg b 552 8))
  conversion_feed_id := seg b 560 32
  max_live_risk_quote_e6 := leValue (seg b 592 8)
  max_pool_fee_quote_e6 := leValue (seg b 600 8)

/-- The checks `decode` makes besides the check of `encode` (orders.rs:315-320, `header` at
    orders.rs:372 and `zero` at orders.rs:380): 640 bytes, the magic, the version 1, byte 15 zero,
    bytes 534..536 zero and bytes 608..640 zero. -/
def header (b : List Nat) : Bool :=
  b.length == 640 && seg b 0 8 == MAGIC && seg b 8 1 == [1] && seg b 15 1 == [0] &&
    seg b 534 2 == zeros 2 && seg b 608 32 == zeros 32

/-- `decode`: the fields of bytes that pass the checks and whose fields pass the check of `encode`
    (orders.rs:366), `InvalidAccountData` otherwise. -/
def decode (b : List Nat) : Except Nat Record :=
  if header b && valid (fields b) then .ok (fields b) else .error INVALID_ACCOUNT_DATA

end Spec.OrderIntentCodec
