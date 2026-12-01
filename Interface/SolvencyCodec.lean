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
# Interface of the extracted codecs of `MarketSolvencyVNext`

Interface of the extracted codecs of `MarketSolvencyVNext` (`encode`, `state/accounts.rs:541`;
`decode`, :615) and of its joint observation `JointObservationVNext` (`encode` :437, `decode`
:467, `validate_common` :507, `is_zero` :502), programs/engine at commit d8a4d29f. The two account
types are abstract, read through `fields` / `jfields`, records of their fields with their Rust
types; `Layout` and `JoLayout` state the bytes of an encoding field by field (a number as its Rust
`to_le_bytes`, an enum as its `repr(u8)` value, a `bool` as 0 or 1). `validate_intrinsic` and
`decode` of the solvency account are hand models, not extractions (TRUST).

No extracted body: `EncodeRefines`, `JoDecodeRefines`, `JoChecksRefines` and `DecodeRefines` state
what the extracted functions return; the extracted code and the proofs that it satisfies them are
kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SolvencyCodec

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The bytes `w` at offset `k` of `b`. -/
def At (b : List Std.U8) (k : Nat) (w : List Std.U8) : Prop := b.slice k (k + w.length) = w

/-- The bytes `i ..< j` of `b` are zero. -/
def Zeros (b : List Std.U8) (i j : Nat) : Prop := ∀ x ∈ b.slice i j, x = 0#u8

/-- `MARKET_SOLVENCY_MAGIC`, `b"msclv160"`. -/
def MAGIC : List Std.U8 := [109#u8, 115#u8, 99#u8, 108#u8, 118#u8, 49#u8, 54#u8, 48#u8]
/-- `FUNDED_SOLVENCY_MARKER`, `b"D2Q6B001"`. -/
def FUNDED_MARKER : List Std.U8 := [68#u8, 50#u8, 81#u8, 54#u8, 66#u8, 48#u8, 48#u8, 49#u8]
/-- `SIDE_AGGREGATES_MARKER`, `b"D2Q6S001"`. -/
def SIDE_MARKER : List Std.U8 := [68#u8, 50#u8, 81#u8, 54#u8, 83#u8, 48#u8, 48#u8, 49#u8]
/-- `SECURE_REF_MARKER_LIFTED`, `b"D2SRL003"`. -/
def LIFTED_MARKER : List Std.U8 := [68#u8, 50#u8, 83#u8, 82#u8, 76#u8, 48#u8, 48#u8, 51#u8]
/-- `SECURE_REF_MARKER_INTERIM`, `b"D2SRI003"`. -/
def INTERIM_MARKER : List Std.U8 := [68#u8, 50#u8, 83#u8, 82#u8, 73#u8, 48#u8, 48#u8, 51#u8]
/-- `CLOSEOUT_CAPACITY_MARKER`, `b"CLSCAPV1"`. -/
def CAPACITY_MARKER : List Std.U8 := [67#u8, 76#u8, 83#u8, 67#u8, 65#u8, 80#u8, 86#u8, 49#u8]

/-- The fields of a `JointObservationVNext`. -/
structure JoFields where
  joint_observation_hash : Array Std.U8 32#usize
  ordinary_config_revision : Std.U64
  ordinary_snapshot_revision : Std.U64
  ordinary_twap_revision : Std.U64
  ordinary_observation_slot : Std.U64
  ordinary_valid_until_slot : Std.U64
  ordinary_publish_time : Std.I64
  ordinary_point_price : Std.U64
  collateral_revision : Std.U64
  collateral_input0_snapshot_revision : Std.U64
  collateral_input1_snapshot_revision : Std.U64
  collateral_observation_slot0 : Std.U64
  collateral_observation_slot1 : Std.U64
  collateral_valid_until_slot : Std.U64
  collateral_p_lo_q64 : Std.U128
  collateral_p_hi_q64 : Std.U128
  normalized_cap_quote_e6 : Std.U64
  represented_funding_revision : Std.U64
  acceptance_slot : Std.U64
  joint_valid_until_slot : Std.U64
  collateral_materialization_slot : Std.U64
  accepted_feed_oi_revision : Std.U64
  via_ordered_input_hash : Array Std.U8 32#usize

/-- `FundedLossVNext`. -/
structure FundedFields where
  remaining_quote_e6 : Std.U64
  spent_quote_e6 : Std.U128

/-- `SideAggregatesVNext`. -/
structure SideFields where
  long_floor_normalized_base_q64 : Std.U128
  short_abs_entry_quote_notional : Std.U64
  long_entry_max : Std.U64

/-- `SecureReferenceVNext`. -/
structure SecureFields where
  lifted : Bool
  ref_q32 : Std.U128
  slot : Std.U64
  unix : Std.I64

/-- `CloseoutCapacityVNext`. -/
structure CapacityFields where
  ready : Bool
  max_absorbable_quote_e6 : Std.U64
  source_margin_revision : Std.U64
  source_solvency_revision : Std.U64
  observation_hash : Array Std.U8 32#usize
  acceptance_slot : Std.U64

/-- The fields of a `MarketSolvencyVNext`; `status` and `phase` are the `repr(u8)` values of the
    two enums, `gross_abs_size_x_funding_checkpoint` the three limbs of the `U192VNext`. -/
structure Fields where
  status : Std.U8
  bump : Std.U8
  market : Array Std.U8 32#usize
  market_incarnation : Std.U64
  collateral_descriptor : Array Std.U8 32#usize
  descriptor_hash : Array Std.U8 32#usize
  market_margin : Array Std.U8 32#usize
  open_positive_liability_upper_quote_e6 : Std.U64
  terminal_positive_quote_e6_total : Std.U64
  terminal_asset_quote_e6 : Std.U64
  terminal_h_q64 : Std.U128
  terminal_p_lo_q64 : Std.U128
  terminal_p_hi_q64 : Std.U128
  position_obligation_count : Std.U32
  phase : Std.U8
  transition_nonce : Std.U64
  solvency_revision : Std.U64
  last_joint_observation : JoFields
  funding_state_revision : Std.U64
  cumulative_funding_index_q64_64 : Std.I128
  last_funding_accrual_slot : Std.U64
  funding_index_pre_division_remainder : Std.I16
  terminal_funding_frozen_at_slot : Std.U64
  gross_floor_normalized_base_q64 : Std.U128
  gross_abs_entry_quote_notional : Std.U64
  gross_abs_size_x_funding_checkpoint : Array Std.U64 3#usize
  funded_loss : Option FundedFields
  side_aggregates : Option SideFields
  secure_reference : Option SecureFields
  closeout_capacity : Option CapacityFields

/-- The 256 bytes of a joint observation: each field at its offset, bytes 216..224 zero. -/
def JoLayout (b : List Std.U8) (j : JoFields) : Prop :=
  b.length = 256 ∧
  At b 0 j.joint_observation_hash.val ∧
  At b 32 (core.num.U64.to_le_bytes j.ordinary_config_revision).val ∧
  At b 40 (core.num.U64.to_le_bytes j.ordinary_snapshot_revision).val ∧
  At b 48 (core.num.U64.to_le_bytes j.ordinary_twap_revision).val ∧
  At b 56 (core.num.U64.to_le_bytes j.ordinary_observation_slot).val ∧
  At b 64 (core.num.U64.to_le_bytes j.ordinary_valid_until_slot).val ∧
  At b 72 (core.num.I64.to_le_bytes j.ordinary_publish_time).val ∧
  At b 80 (core.num.U64.to_le_bytes j.ordinary_point_price).val ∧
  At b 88 (core.num.U64.to_le_bytes j.collateral_revision).val ∧
  At b 96 (core.num.U64.to_le_bytes j.collateral_input0_snapshot_revision).val ∧
  At b 104 (core.num.U64.to_le_bytes j.collateral_input1_snapshot_revision).val ∧
  At b 112 (core.num.U64.to_le_bytes j.collateral_observation_slot0).val ∧
  At b 120 (core.num.U64.to_le_bytes j.collateral_observation_slot1).val ∧
  At b 128 (core.num.U64.to_le_bytes j.collateral_valid_until_slot).val ∧
  At b 136 (core.num.U128.to_le_bytes j.collateral_p_lo_q64).val ∧
  At b 152 (core.num.U128.to_le_bytes j.collateral_p_hi_q64).val ∧
  At b 168 (core.num.U64.to_le_bytes j.normalized_cap_quote_e6).val ∧
  At b 176 (core.num.U64.to_le_bytes j.represented_funding_revision).val ∧
  At b 184 (core.num.U64.to_le_bytes j.acceptance_slot).val ∧
  At b 192 (core.num.U64.to_le_bytes j.joint_valid_until_slot).val ∧
  At b 200 (core.num.U64.to_le_bytes j.collateral_materialization_slot).val ∧
  At b 208 (core.num.U64.to_le_bytes j.accepted_feed_oi_revision).val ∧
  Zeros b 216 224 ∧
  At b 224 j.via_ordered_input_hash.val

/-- Every field of a joint observation is zero: `is_zero`, the derived `==` against `default()`. -/
def JoZero (j : JoFields) : Prop :=
  (∀ x ∈ j.joint_observation_hash.val, x.val = 0) ∧ j.ordinary_config_revision.val = 0 ∧
  j.ordinary_snapshot_revision.val = 0 ∧ j.ordinary_twap_revision.val = 0 ∧
  j.ordinary_observation_slot.val = 0 ∧ j.ordinary_valid_until_slot.val = 0 ∧
  j.ordinary_publish_time.val = 0 ∧ j.ordinary_point_price.val = 0 ∧
  j.collateral_revision.val = 0 ∧ j.collateral_input0_snapshot_revision.val = 0 ∧
  j.collateral_input1_snapshot_revision.val = 0 ∧ j.collateral_observation_slot0.val = 0 ∧
  j.collateral_observation_slot1.val = 0 ∧ j.collateral_valid_until_slot.val = 0 ∧
  j.collateral_p_lo_q64.val = 0 ∧ j.collateral_p_hi_q64.val = 0 ∧
  j.normalized_cap_quote_e6.val = 0 ∧ j.represented_funding_revision.val = 0 ∧
  j.acceptance_slot.val = 0 ∧ j.joint_valid_until_slot.val = 0 ∧
  j.collateral_materialization_slot.val = 0 ∧ j.accepted_feed_oi_revision.val = 0 ∧
  (∀ x ∈ j.via_ordered_input_hash.val, x.val = 0)

/-- The refusals of `validate_common` after its all-zero test (`state/accounts.rs:510-533`), in the
    order of the Rust: a zero hash, revision, slot, price or lower bound, a lower bound above the
    upper bound, and the slots out of order. -/
def JoFail (j : JoFields) : Prop :=
  (∀ x ∈ j.joint_observation_hash.val, x.val = 0) ∨ j.ordinary_config_revision.val = 0 ∨
  j.ordinary_snapshot_revision.val = 0 ∨ j.ordinary_observation_slot.val = 0 ∨
  j.ordinary_valid_until_slot.val = 0 ∨ j.ordinary_point_price.val = 0 ∨
  j.collateral_revision.val = 0 ∨ j.collateral_valid_until_slot.val = 0 ∨
  j.collateral_p_lo_q64.val = 0 ∨ j.collateral_p_lo_q64.val > j.collateral_p_hi_q64.val ∨
  j.represented_funding_revision.val = 0 ∨ j.acceptance_slot.val = 0 ∨
  j.joint_valid_until_slot.val = 0 ∨
  j.ordinary_observation_slot.val > j.acceptance_slot.val ∨
  j.acceptance_slot.val > j.ordinary_valid_until_slot.val ∨
  j.acceptance_slot.val > j.collateral_valid_until_slot.val ∨
  j.joint_valid_until_slot.val < j.acceptance_slot.val ∨
  j.joint_valid_until_slot.val > min j.ordinary_valid_until_slot.val
      j.collateral_valid_until_slot.val

/-- The 768 bytes of a solvency account: the magic, the version 1, each field at its offset, the
    joint observation's 256 bytes at 248, each optional part behind its marker, every other byte
    zero. -/
def Layout (b : List Std.U8) (f : Fields) : Prop :=
  b.length = 768 ∧
  At b 0 MAGIC ∧
  At b 8 [1#u8] ∧
  At b 9 [f.status] ∧
  At b 10 [f.bump] ∧
  Zeros b 11 16 ∧
  At b 16 f.market.val ∧
  At b 48 (core.num.U64.to_le_bytes f.market_incarnation).val ∧
  At b 56 f.collateral_descriptor.val ∧
  At b 88 f.descriptor_hash.val ∧
  At b 120 f.market_margin.val ∧
  At b 152 (core.num.U64.to_le_bytes f.open_positive_liability_upper_quote_e6).val ∧
  At b 160 (core.num.U64.to_le_bytes f.terminal_positive_quote_e6_total).val ∧
  At b 168 (core.num.U64.to_le_bytes f.terminal_asset_quote_e6).val ∧
  At b 176 (core.num.U128.to_le_bytes f.terminal_h_q64).val ∧
  At b 192 (core.num.U128.to_le_bytes f.terminal_p_lo_q64).val ∧
  At b 208 (core.num.U128.to_le_bytes f.terminal_p_hi_q64).val ∧
  At b 224 (core.num.U32.to_le_bytes f.position_obligation_count).val ∧
  At b 228 [f.phase] ∧
  Zeros b 229 232 ∧
  At b 232 (core.num.U64.to_le_bytes f.transition_nonce).val ∧
  At b 240 (core.num.U64.to_le_bytes f.solvency_revision).val ∧
  JoLayout (b.slice 248 504) f.last_joint_observation ∧
  At b 504 (core.num.U64.to_le_bytes f.funding_state_revision).val ∧
  At b 512 (core.num.I128.to_le_bytes f.cumulative_funding_index_q64_64).val ∧
  At b 528 (core.num.U64.to_le_bytes f.last_funding_accrual_slot).val ∧
  At b 536 (core.num.I16.to_le_bytes f.funding_index_pre_division_remainder).val ∧
  At b 544 (core.num.U64.to_le_bytes f.terminal_funding_frozen_at_slot).val ∧
  At b 552 (core.num.U128.to_le_bytes f.gross_floor_normalized_base_q64).val ∧
  At b 568 (core.num.U64.to_le_bytes f.gross_abs_entry_quote_notional).val ∧
  Zeros b 538 544 ∧
  At b 576 (core.num.U64.to_le_bytes (f.gross_abs_size_x_funding_checkpoint.val.getD 0 0#u64)).val ∧
  At b 584 (core.num.U64.to_le_bytes (f.gross_abs_size_x_funding_checkpoint.val.getD 1 0#u64)).val ∧
  At b 592 (core.num.U64.to_le_bytes (f.gross_abs_size_x_funding_checkpoint.val.getD 2 0#u64)).val ∧
  (match f.side_aggregates, f.funded_loss with
    | some d, _ => At b 600 SIDE_MARKER ∧
        At b 608 (core.num.U128.to_le_bytes d.long_floor_normalized_base_q64).val ∧
        At b 624 (core.num.U64.to_le_bytes d.short_abs_entry_quote_notional).val ∧
        At b 752 (core.num.U64.to_le_bytes d.long_entry_max).val
    | none, some l => At b 600 FUNDED_MARKER ∧
        At b 608 (core.num.U64.to_le_bytes l.remaining_quote_e6).val ∧
        At b 616 (core.num.U128.to_le_bytes l.spent_quote_e6).val ∧ Zeros b 752 760
    | none, none => Zeros b 600 632 ∧ Zeros b 752 760) ∧
  (match f.secure_reference with
    | some r => At b 632 (if r.lifted then LIFTED_MARKER else INTERIM_MARKER) ∧
        At b 640 (core.num.U128.to_le_bytes r.ref_q32).val ∧
        At b 656 (core.num.U64.to_le_bytes r.slot).val ∧
        At b 664 (core.num.I64.to_le_bytes r.unix).val
    | none => Zeros b 632 672) ∧
  (match f.closeout_capacity with
    | some c => At b 672 CAPACITY_MARKER ∧ At b 680 [if c.ready then 1#u8 else 0#u8] ∧
        Zeros b 681 688 ∧ At b 688 (core.num.U64.to_le_bytes c.max_absorbable_quote_e6).val ∧
        At b 696 (core.num.U64.to_le_bytes c.source_margin_revision).val ∧
        At b 704 (core.num.U64.to_le_bytes c.source_solvency_revision).val ∧
        At b 712 c.observation_hash.val ∧ At b 744 (core.num.U64.to_le_bytes c.acceptance_slot).val
    | none => Zeros b 672 752) ∧
  Zeros b 760 768

/-- The extracted functions, the error type and its reading as a code; `S` is
    `MarketSolvencyVNext`, `J` is `JointObservationVNext`, `jo` the account's
    `last_joint_observation`. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  J : Type
  fields : S → Fields
  jfields : J → JoFields
  jo : S → J
  validate_intrinsic : S → Result (core.result.Result Unit E)
  validate_common : J → Result (core.result.Result Unit E)
  encode : S → Result (core.result.Result (Array Std.U8 768#usize) E)
  decode : Slice Std.U8 → Result (core.result.Result S E)
  jo_encode : J → Result (core.result.Result (Array Std.U8 256#usize) E)
  jo_decode : Slice Std.U8 → Result (core.result.Result J E)
  jo_is_zero : J → Result Bool

/-- The statements on the encoders. The two validations return, `Ok` or `InvalidAccountData`.
    `JointObservationVNext::encode` returns `Ok` of bytes laid out as `JoLayout` exactly when
    `validate_common` accepts, `InvalidAccountData` otherwise; `MarketSolvencyVNext::encode`
    returns `Ok` of bytes laid out as `Layout` exactly when `validate_intrinsic` accepts the account
    and `validate_common` its joint observation, `InvalidAccountData` otherwise. -/
structure EncodeRefines (m : Model) : Prop where
  jo_fields : ∀ s, (m.fields s).last_joint_observation = m.jfields (m.jo s)
  status_lt : ∀ s, (m.fields s).status.val < 3
  phase_lt : ∀ s, (m.fields s).phase.val < 3
  validate_intrinsic : ∀ s, m.validate_intrinsic s = ok (.Ok ()) ∨
    ∃ e, m.validate_intrinsic s = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA
  validate_common : ∀ j, m.validate_common j = ok (.Ok ()) ∨
    ∃ e, m.validate_common j = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA
  jo_encode_ok : ∀ j, m.validate_common j = ok (.Ok ()) →
    ∃ a, m.jo_encode j = ok (.Ok a) ∧ JoLayout a.val (m.jfields j)
  jo_encode_err : ∀ j, m.validate_common j ≠ ok (.Ok ()) →
    ∃ e, m.jo_encode j = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA
  encode_ok : ∀ s, m.validate_intrinsic s = ok (.Ok ()) → m.validate_common (m.jo s) = ok (.Ok ()) →
    ∃ a, m.encode s = ok (.Ok a) ∧ Layout a.val (m.fields s)
  encode_err : ∀ s, ¬ (m.validate_intrinsic s = ok (.Ok ()) ∧
      m.validate_common (m.jo s) = ok (.Ok ())) →
    ∃ e, m.encode s = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA

/-- The statements on `JointObservationVNext::decode`. Two observations laid out as the same bytes
    are equal (`jfields` keeps every field). On every input the decoder returns: `Ok j` with the
    input laid out as `JoLayout` of `j` and `validate_common` accepting `j`, or
    `InvalidAccountData`, and then no observation `validate_common` accepts is laid out as the
    input. -/
structure JoDecodeRefines (m : Model) : Prop where
  jo_unique : ∀ b j j', JoLayout b (m.jfields j) → JoLayout b (m.jfields j') → j = j'
  jo_decode : ∀ b, ∃ y, m.jo_decode b = ok y ∧
    match y with
    | .Ok j => JoLayout b.val (m.jfields j) ∧ m.validate_common j = ok (.Ok ())
    | .Err e => m.code e = INVALID_ACCOUNT_DATA ∧
        ¬ ∃ j, JoLayout b.val (m.jfields j) ∧ m.validate_common j = ok (.Ok ())

/-- The statements on `JointObservationVNext::is_zero` and `validate_common`: `is_zero` returns
    whether every field is zero; `validate_common` returns `Ok` on an observation whose fields are
    all zero or to which no refusal of `JoFail` applies, and `InvalidAccountData` otherwise. -/
structure JoChecksRefines (m : Model) : Prop where
  is_zero : ∀ j, ∃ z, m.jo_is_zero j = ok z ∧ (z = true ↔ JoZero (m.jfields j))
  validate_common : ∀ j, (JoZero (m.jfields j) ∨ ¬ JoFail (m.jfields j) →
      m.validate_common j = ok (.Ok ())) ∧
    (¬ (JoZero (m.jfields j) ∨ ¬ JoFail (m.jfields j)) →
      ∃ e, m.validate_common j = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA)

/-- The statements on `MarketSolvencyVNext::decode`. On every input the decoder returns: `Ok s`
    with the input laid out as `Layout` of `s`, `validate_intrinsic` accepting `s` and
    `validate_common` its joint observation, or `InvalidAccountData`. On the bytes of an account
    the two validations accept, it returns that account. -/
structure DecodeRefines (m : Model) : Prop where
  decode : ∀ b, ∃ y, m.decode b = ok y ∧
    match y with
    | .Ok s => Layout b.val (m.fields s) ∧ m.validate_intrinsic s = ok (.Ok ()) ∧
        m.validate_common (m.jo s) = ok (.Ok ())
    | .Err e => m.code e = INVALID_ACCOUNT_DATA
  decode_ok : ∀ b s, Layout b.val (m.fields s) → m.validate_intrinsic s = ok (.Ok ()) →
    m.validate_common (m.jo s) = ok (.Ok ()) → m.decode b = ok (.Ok s)

end Interface.SolvencyCodec
