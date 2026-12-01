/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Array
public import Aeneas.Std.Slice
public import Aeneas.Std.Scalar.CoreConvertNum

/-!
# Interface of the extracted codec of `PositionVNext`

Interface of the extracted codec of `PositionVNext` (`encode`, `state/accounts.rs:849`;
`decode`, :893), programs/engine at commit d8a4d29f. The position type is abstract, read through
`fields`, the record of its fields with their Rust types; `Layout` states the bytes of an
encoding field by field (a number as its Rust `to_le_bytes`, the status as its `repr(u8)` value,
a `bool` as 0 or 1, byte 413 the two flags). `pnl_remainder` is not stored. `validate_intrinsic`
is a hand model, not an extraction (TRUST).

No extracted body: `EncodeRefines` and `DecodeRefines` state what the extracted functions return;
the extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.PositionCodec

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The bytes `w` at offset `k` of `b`. -/
def At (b : List Std.U8) (k : Nat) (w : List Std.U8) : Prop := b.slice k (k + w.length) = w

/-- The bytes `i ..< j` of `b` are zero. -/
def Zeros (b : List Std.U8) (i j : Nat) : Prop := ∀ x ∈ b.slice i j, x = 0#u8

/-- `POSITION_MAGIC`, `b"posclv16"`. -/
def MAGIC : List Std.U8 := [112#u8, 111#u8, 115#u8, 99#u8, 108#u8, 118#u8, 49#u8, 54#u8]

/-- The fields of a `PositionVNext`; `status` is the `repr(u8)` value of the enum. -/
structure Fields where
  status : Std.U8
  bump : Std.U8
  market : Array Std.U8 32#usize
  market_incarnation : Std.U64
  collateral_descriptor : Array Std.U8 32#usize
  descriptor_hash : Array Std.U8 32#usize
  trader_root : Array Std.U8 32#usize
  epoch : Std.U64
  signed_size_quote_e6 : Std.I64
  entry_price_parent_mantissa : Std.U64
  entry_notional_quote_e6 : Std.U64
  pnl_remainder : Std.I128
  episode_closed_slot : Std.U64
  episode_closed_unix_ts : Std.I64
  funding_checkpoint : Std.I128
  funding_remainder : Std.I128
  allocated_atoms : Std.U64
  locked_fee_bps : Std.U16
  initial_margin_bps : Std.U16
  locked_min_pnl_for_fee_quote_e6 : Std.U64
  forced_close_reward_revision : Std.U64
  terminal_gross_credit_quote_e6 : Std.U64
  open_nonce : Std.U64
  final_nonce : Std.U64
  terminal_transition_nonce : Std.U64
  position_revision : Std.U64
  trading_session : Array Std.U8 32#usize
  authorization_lane : Array Std.U8 32#usize
  authorization_lane_sequence : Std.U64
  authorization_lane_id : Std.U16
  episode_pending : Std.U8
  forced_close_kind : Std.U8
  forced_close_beneficiary : Array Std.U8 32#usize
  forced_close_reward_accrued : Bool

/-- The 416 bytes of a position: the magic, the version 1, each field at its offset, at 413 the
    byte `(episode_pending != 0) | (forced_close_kind != 0) << 1`, every other byte zero. -/
def Layout (b : List Std.U8) (f : Fields) : Prop :=
  b.length = 416 ∧
  At b 0 MAGIC ∧
  At b 8 [1#u8] ∧
  At b 9 [f.status] ∧
  At b 10 [f.bump] ∧
  Zeros b 11 16 ∧
  At b 16 f.market.val ∧
  At b 48 (core.num.U64.to_le_bytes f.market_incarnation).val ∧
  At b 56 f.collateral_descriptor.val ∧
  At b 88 f.descriptor_hash.val ∧
  At b 120 f.trader_root.val ∧
  At b 152 (core.num.U64.to_le_bytes f.epoch).val ∧
  At b 160 (core.num.I64.to_le_bytes f.signed_size_quote_e6).val ∧
  At b 168 (core.num.U64.to_le_bytes f.entry_price_parent_mantissa).val ∧
  At b 176 (core.num.U64.to_le_bytes f.entry_notional_quote_e6).val ∧
  At b 184 (core.num.U64.to_le_bytes f.episode_closed_slot).val ∧
  At b 192 (core.num.I64.to_le_bytes f.episode_closed_unix_ts).val ∧
  At b 200 (core.num.I128.to_le_bytes f.funding_checkpoint).val ∧
  At b 216 (core.num.I128.to_le_bytes f.funding_remainder).val ∧
  At b 232 (core.num.U64.to_le_bytes f.allocated_atoms).val ∧
  At b 240 (core.num.U16.to_le_bytes f.locked_fee_bps).val ∧
  At b 242 (core.num.U16.to_le_bytes f.initial_margin_bps).val ∧
  At b 248 (core.num.U64.to_le_bytes f.locked_min_pnl_for_fee_quote_e6).val ∧
  Zeros b 244 248 ∧
  At b 256 (core.num.U64.to_le_bytes f.forced_close_reward_revision).val ∧
  At b 264 (core.num.U64.to_le_bytes f.terminal_gross_credit_quote_e6).val ∧
  At b 272 (core.num.U64.to_le_bytes f.open_nonce).val ∧
  At b 280 (core.num.U64.to_le_bytes f.final_nonce).val ∧
  At b 288 (core.num.U64.to_le_bytes f.terminal_transition_nonce).val ∧
  At b 296 (core.num.U64.to_le_bytes f.position_revision).val ∧
  At b 304 f.trading_session.val ∧
  At b 336 f.authorization_lane.val ∧
  At b 368 (core.num.U64.to_le_bytes f.authorization_lane_sequence).val ∧
  At b 376 (core.num.U16.to_le_bytes f.authorization_lane_id).val ∧
  At b 378 [f.episode_pending] ∧
  At b 379 [f.forced_close_kind] ∧
  At b 380 f.forced_close_beneficiary.val ∧
  At b 412 [if f.forced_close_reward_accrued then 1#u8 else 0#u8] ∧
  At b 413 [if f.episode_pending.val ≠ 0 then (if f.forced_close_kind.val ≠ 0 then 3#u8 else 1#u8)
    else (if f.forced_close_kind.val ≠ 0 then 2#u8 else 0#u8)] ∧
  Zeros b 414 416

/-- The extracted functions, the error type and its reading as a code; `S` is `PositionVNext`. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  fields : S → Fields
  validate_locked_fee_bps : Std.U16 → Result (core.result.Result Unit E)
  validate_intrinsic : S → Result (core.result.Result Unit E)
  encode : S → Result (core.result.Result (Array Std.U8 416#usize) E)
  decode : Slice Std.U8 → Result (core.result.Result S E)

/-- The statements on the encoder. The validation returns, `Ok` or `InvalidAccountData`;
    `validate_locked_fee_bps` accepts 0 and 100..=5000. `PositionVNext::encode` returns `Ok` of
    bytes laid out as `Layout` exactly when `validate_locked_fee_bps` accepts the fee and
    `validate_intrinsic` the position, `InvalidAccountData` otherwise. -/
structure EncodeRefines (m : Model) : Prop where
  status_lt : ∀ s, (m.fields s).status.val < 6
  validate_intrinsic : ∀ s, m.validate_intrinsic s = ok (.Ok ()) ∨
    ∃ e, m.validate_intrinsic s = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA
  fee : ∀ v, (v.val = 0 ∨ (100 ≤ v.val ∧ v.val ≤ 5000) →
      m.validate_locked_fee_bps v = ok (.Ok ())) ∧
    (¬ (v.val = 0 ∨ (100 ≤ v.val ∧ v.val ≤ 5000)) →
      ∃ e, m.validate_locked_fee_bps v = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA)
  encode_ok : ∀ s, m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) →
    m.validate_intrinsic s = ok (.Ok ()) →
    ∃ a, m.encode s = ok (.Ok a) ∧ Layout a.val (m.fields s)
  encode_err : ∀ s, ¬ (m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
    m.validate_intrinsic s = ok (.Ok ())) →
    ∃ e, m.encode s = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA

/-- The statements on `PositionVNext::decode`. The validation accepts only positions whose
    `pnl_remainder` (not stored) is zero; two positions laid out as the same bytes with the same
    `pnl_remainder` are equal (`fields` keeps every other field). On every input the decoder
    returns: `Ok s` with the input laid out as `Layout` of `s`, `pnl_remainder` zero and both checks
    accepting `s`, or `InvalidAccountData`, and then no position both checks accept is laid out as
    the input. -/
structure DecodeRefines (m : Model) : Prop where
  pnl_of_valid : ∀ s, m.validate_intrinsic s = ok (.Ok ()) → (m.fields s).pnl_remainder = 0#i128
  unique : ∀ b s s', Layout b (m.fields s) → Layout b (m.fields s') →
    (m.fields s).pnl_remainder = (m.fields s').pnl_remainder → s = s'
  decode : ∀ b, ∃ y, m.decode b = ok y ∧
    match y with
    | .Ok s => Layout b.val (m.fields s) ∧ (m.fields s).pnl_remainder = 0#i128 ∧
        m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
        m.validate_intrinsic s = ok (.Ok ())
    | .Err e => m.code e = INVALID_ACCOUNT_DATA ∧
        ¬ ∃ s, Layout b.val (m.fields s) ∧
          m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
          m.validate_intrinsic s = ok (.Ok ())

end Interface.PositionCodec
