/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SolvencyCodec
public import Interface.PositionCodec

/-!
# Interface of the checks of `MarketSolvencyVNext::validate_intrinsic`

Interface of the checks of `MarketSolvencyVNext::validate_intrinsic` (`state/accounts.rs:721`) and
`PositionVNext::validate_intrinsic` (:948), programs/engine at commit d8a4d29f, read through the
fields of `Interface.SolvencyCodec` and `Interface.PositionCodec`. `SolvencyOk` and `PositionOk`
are the checks of the two bodies in the order of the Rust, each `return Err(InvalidAccountData)` a
test that fails; the two statements say that each validation returns `Ok` on the values that pass
its test and `InvalidAccountData` on all others.

No extracted body: `SolvencyChecksRefines` and `PositionChecksRefines` state what the extracted
functions return; the extracted code and the proofs that it satisfies them are kept outside this
repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.AccountChecks

/-- `JointObservationVNext::is_zero` (`state/accounts.rs:502`) on the fields of an observation:
    every field is zero. -/
def joZeroB (j : SolvencyCodec.JoFields) : Bool :=
  j.joint_observation_hash.val.all (fun b => b.val == 0) && j.ordinary_config_revision.val == 0 &&
  j.ordinary_snapshot_revision.val == 0 && j.ordinary_twap_revision.val == 0 &&
  j.ordinary_observation_slot.val == 0 && j.ordinary_valid_until_slot.val == 0 &&
  j.ordinary_publish_time.val == 0 && j.ordinary_point_price.val == 0 &&
  j.collateral_revision.val == 0 && j.collateral_input0_snapshot_revision.val == 0 &&
  j.collateral_input1_snapshot_revision.val == 0 && j.collateral_observation_slot0.val == 0 &&
  j.collateral_observation_slot1.val == 0 && j.collateral_valid_until_slot.val == 0 &&
  j.collateral_p_lo_q64.val == 0 && j.collateral_p_hi_q64.val == 0 &&
  j.normalized_cap_quote_e6.val == 0 && j.represented_funding_revision.val == 0 &&
  j.acceptance_slot.val == 0 && j.joint_valid_until_slot.val == 0 &&
  j.collateral_materialization_slot.val == 0 && j.accepted_feed_oi_revision.val == 0 &&
  j.via_ordered_input_hash.val.all (fun b => b.val == 0)

/-- The checks of `MarketSolvencyVNext::validate_intrinsic` (`state/accounts.rs:721-845`), in the
    order of the Rust: an account passes when no `return Err(InvalidAccountData)` is reached.
    `status` 0, 1, 2 is `Uninitialized`, `Live`, `Terminal`; `phase` 0, 1, 2 is `Inactive`,
    `Collecting`, `ClaimsReady`; `SECURE_ONE_Q32 = 2^32` and `SECURE_P_MAX_Q32 = (2^64 - 1) * 2^32`
    (`secure.rs:13-14`); `gross_abs_size_x_funding_checkpoint.is_zero()` is "its three limbs are
    zero"; the final `match` on the status, the phase and `terminal_funding_frozen_at_slot != 0`
    keeps the arms of the Rust, every other combination refused. -/
def SolvencyOk (f : SolvencyCodec.Fields) : Bool :=
  let uninit := f.status.val == 0
  let live := f.status.val == 1
  let jz := joZeroB f.last_joint_observation
  let wide0 := f.gross_abs_size_x_funding_checkpoint.val.all (fun l => l.val == 0)
  (decide (-8999 ≤ f.funding_index_pre_division_remainder.val) &&
    decide (f.funding_index_pre_division_remainder.val ≤ 8999) &&
    f.cumulative_funding_index_q64_64.val != -2 ^ 127) &&
  (jz == uninit) &&
  (jz ||
    f.last_joint_observation.represented_funding_revision.val == f.funding_state_revision.val) &&
  (!uninit || (f.open_positive_liability_upper_quote_e6.val == 0 &&
    f.terminal_positive_quote_e6_total.val == 0 && f.terminal_asset_quote_e6.val == 0 &&
    f.terminal_h_q64.val == 0 && f.terminal_p_lo_q64.val == 0 && f.terminal_p_hi_q64.val == 0 &&
    f.position_obligation_count.val == 0 && f.transition_nonce.val == 0 &&
    f.solvency_revision.val == 0 && f.funding_state_revision.val == 0 &&
    f.cumulative_funding_index_q64_64.val == 0 && f.last_funding_accrual_slot.val == 0 &&
    f.funding_index_pre_division_remainder.val == 0 && f.terminal_funding_frozen_at_slot.val == 0 &&
    f.gross_floor_normalized_base_q64.val == 0 && f.gross_abs_entry_quote_notional.val == 0 &&
    wide0)) &&
  (match f.funded_loss with
   | none => true
   | some x => !((uninit && (x.remaining_quote_e6.val != 0 || x.spent_quote_e6.val != 0)) ||
       decide (f.gross_abs_entry_quote_notional.val > x.remaining_quote_e6.val) ||
       (live &&
         f.open_positive_liability_upper_quote_e6.val != f.gross_abs_entry_quote_notional.val))) &&
  (match f.side_aggregates with
   | none => true
   | some d => !(f.funded_loss.isSome ||
       ((f.position_obligation_count.val == 0) !=
         (d.long_floor_normalized_base_q64.val == 0 &&
           d.short_abs_entry_quote_notional.val == 0)) ||
       decide (d.long_floor_normalized_base_q64.val > f.gross_floor_normalized_base_q64.val) ||
       decide (d.short_abs_entry_quote_notional.val > f.gross_abs_entry_quote_notional.val) ||
       (d.long_floor_normalized_base_q64.val == 0 && d.long_entry_max.val != 0))) &&
  (match f.secure_reference with
   | none => true
   | some r =>
     let zero := r.ref_q32.val == 0 && r.slot.val == 0 && r.unix.val == 0
     !(f.funded_loss.isNone || (uninit != zero) ||
       (!zero && (!(decide (2 ^ 32 ≤ r.ref_q32.val) &&
           decide (r.ref_q32.val ≤ (2 ^ 64 - 1) * 2 ^ 32)) ||
         decide (r.slot.val > f.last_joint_observation.acceptance_slot.val))))) &&
  (match f.closeout_capacity with
   | none => true
   | some c => !(!live || c.source_margin_revision.val == 0 ||
       decide (c.source_solvency_revision.val ≥ f.solvency_revision.val) ||
       c.observation_hash.val.all (fun b => b.val == 0) || c.acceptance_slot.val == 0)) &&
  (match f.status.val, f.phase.val, f.terminal_funding_frozen_at_slot.val != 0 with
   | 0, 0, false | 1, 0, false => true
   | 2, 1, false =>
     !(f.terminal_asset_quote_e6.val != 0 || f.terminal_h_q64.val != 0 ||
       f.terminal_p_lo_q64.val != 0 || f.terminal_p_hi_q64.val != 0)
   | 2, 1, true =>
     !(decide (f.terminal_h_q64.val > 2 ^ 64) ||
       decide (f.terminal_asset_quote_e6.val > f.terminal_positive_quote_e6_total.val) ||
       f.terminal_p_lo_q64.val == 0 || decide (f.terminal_p_lo_q64.val > f.terminal_p_hi_q64.val))
   | 2, 2, true =>
     !(decide (f.terminal_h_q64.val > 2 ^ 64) || f.terminal_p_lo_q64.val == 0 ||
       decide (f.terminal_p_lo_q64.val > f.terminal_p_hi_q64.val) ||
       f.open_positive_liability_upper_quote_e6.val != 0 || f.position_obligation_count.val != 0 ||
       f.gross_floor_normalized_base_q64.val != 0 || f.gross_abs_entry_quote_notional.val != 0 ||
       !wide0)
   | _, _, _ => false)

/-- The checks of `PositionVNext::validate_intrinsic` (`state/accounts.rs:948-1012`), in the order
    of the Rust: a position passes when no `return Err(InvalidAccountData)` is reached. `status` 0
    to 5 is `Vacant`, `Initialized`, `Open`, `Collected`, `Finalized`, `Liquidated`;
    `u64::try_from(funding_remainder)` succeeds when `0 ≤ funding_remainder < 2^64`, and
    `unsigned_abs` is the absolute value. -/
def PositionOk (f : PositionCodec.Fields) : Bool :=
  let isOpen := f.status.val == 2
  let isCollected := f.status.val == 3
  let isFinalized := f.status.val == 4
  let isFinLiq := f.status.val == 4 || f.status.val == 5
  let inEpisode := isOpen || isCollected || isFinLiq
  let ep := f.episode_pending.val
  let z32 := fun (a : Array Std.U8 32#usize) => a.val.all (fun b => b.val == 0)
  let locatorZero := z32 f.trading_session && z32 f.authorization_lane &&
    f.authorization_lane_sequence.val == 0 && f.authorization_lane_id.val == 0
  let forcedZero := f.forced_close_kind.val == 0 && z32 f.forced_close_beneficiary &&
    f.forced_close_reward_revision.val == 0 && !f.forced_close_reward_accrued
  let forcedValid := (f.forced_close_kind.val == 1 || f.forced_close_kind.val == 2) &&
    !z32 f.forced_close_beneficiary &&
    (f.forced_close_kind.val == 1 || !f.forced_close_reward_accrued)
  !(decide (ep > 1) || (ep != 0 && !inEpisode)) &&
  (if ep == 0 then
     !(f.episode_closed_slot.val != 0 || f.episode_closed_unix_ts.val != 0)
   else
     !(f.open_nonce.val == 0 ||
       (isOpen && (f.final_nonce.val != 0 || f.terminal_transition_nonce.val != 0)) ||
       (isCollected && (f.terminal_transition_nonce.val == 0 || f.final_nonce.val != 0 ||
         f.episode_closed_slot.val == 0)) ||
       (isFinLiq && (f.final_nonce.val == 0 ||
         (f.terminal_transition_nonce.val != 0 && f.episode_closed_slot.val == 0))) ||
       (!(isCollected || isFinLiq) &&
         (f.episode_closed_slot.val != 0 || f.episode_closed_unix_ts.val != 0)) ||
       (f.episode_closed_slot.val == 0 && f.episode_closed_unix_ts.val != 0) ||
       (f.terminal_transition_nonce.val == 0 && f.episode_closed_slot.val != 0))) &&
  f.pnl_remainder.val == 0 &&
  (forcedZero || (forcedValid && ((isOpen || isCollected) || (isFinalized && ep == 1)))) &&
  (if isOpen then
     !(f.signed_size_quote_e6.val == 0 || f.signed_size_quote_e6.val == -2 ^ 63 ||
       f.entry_price_parent_mantissa.val == 0 ||
       f.entry_notional_quote_e6.val != f.signed_size_quote_e6.val.natAbs ||
       f.funding_checkpoint.val == -2 ^ 127 ||
       !(decide (0 ≤ f.funding_remainder.val) && decide (f.funding_remainder.val < 2 ^ 64) &&
         decide (f.funding_remainder.val < (f.signed_size_quote_e6.val.natAbs : Int))) ||
       z32 f.trading_session || z32 f.authorization_lane ||
       f.trading_session.val.map (·.val) == f.authorization_lane.val.map (·.val))
   else locatorZero && f.funding_remainder.val == 0)

/-- The statement on `MarketSolvencyVNext::validate_intrinsic`: it returns `Ok` on an account whose
    fields pass `SolvencyOk` and `InvalidAccountData` on every other account. -/
structure SolvencyChecksRefines (m : SolvencyCodec.Model) : Prop where
  validate_intrinsic : ∀ s,
    (SolvencyOk (m.fields s) = true → m.validate_intrinsic s = ok (.Ok ())) ∧
    (SolvencyOk (m.fields s) = false →
      ∃ e, m.validate_intrinsic s = ok (.Err e) ∧ m.code e = SolvencyCodec.INVALID_ACCOUNT_DATA)

/-- The statement on `PositionVNext::validate_intrinsic`: it returns `Ok` on a position whose fields
    pass `PositionOk` and `InvalidAccountData` on every other position. -/
structure PositionChecksRefines (m : PositionCodec.Model) : Prop where
  validate_intrinsic : ∀ s,
    (PositionOk (m.fields s) = true → m.validate_intrinsic s = ok (.Ok ())) ∧
    (PositionOk (m.fields s) = false →
      ∃ e, m.validate_intrinsic s = ok (.Err e) ∧ m.code e = PositionCodec.INVALID_ACCOUNT_DATA)

end Interface.AccountChecks
