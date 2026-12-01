/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.SolvencyHelpers

/-!
# Headline theorems on the seven checks of `MarketSolvencyVNext::validate_intrinsic`

From `Interface.SolvencyHelpers`: the helpers `solvency_scalars_ok` … `solvency_phase_ok`
(`programs/engine/src/state/accounts.rs:762-883`, program commit 5b65de6c) return on every
account, and all seven answer `true` exactly when the account's fields pass
`Interface.AccountChecks.SolvencyOk`, the test of `MarketSolvencyVNext::validate_intrinsic`.
A concrete account passes all seven specifications, and for each specification a concrete
account it refuses is given.

The statements hold of any model that satisfies `Interface.SolvencyHelpers.Refines`; this file
does not establish that the extraction does.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SolvencyHelpers
open Interface.SolvencyHelpers Spec.SolvencyHelpers

variable {m : Model}

/-- None of the seven helpers panics: each returns a boolean on every account. -/
theorem helpers_return (h : Refines m) (s : m.S) :
    (∃ b, m.solvency_scalars_ok s = ok b) ∧ (∃ b, m.solvency_uninitialized_ok s = ok b) ∧
      (∃ b, m.solvency_funded_ok s = ok b) ∧ (∃ b, m.solvency_side_ok s = ok b) ∧
      (∃ b, m.solvency_secure_ok s = ok b) ∧ (∃ b, m.solvency_capacity_ok s = ok b) ∧
      (∃ b, m.solvency_phase_ok s = ok b) :=
  ⟨⟨_, h.solvency_scalars_ok s⟩, ⟨_, h.solvency_uninitialized_ok s⟩,
    ⟨_, h.solvency_funded_ok s⟩, ⟨_, h.solvency_side_ok s⟩, ⟨_, h.solvency_secure_ok s⟩,
    ⟨_, h.solvency_capacity_ok s⟩, ⟨_, h.solvency_phase_ok s⟩⟩

/-- The seven helpers all answer `true` on an account exactly when its fields pass
    `SolvencyOk`, the test of `MarketSolvencyVNext::validate_intrinsic`. -/
theorem helpers_true_iff_solvencyOk (h : Refines m) (s : m.S) :
    (m.solvency_scalars_ok s = ok true ∧ m.solvency_uninitialized_ok s = ok true ∧
      m.solvency_funded_ok s = ok true ∧ m.solvency_side_ok s = ok true ∧
      m.solvency_secure_ok s = ok true ∧ m.solvency_capacity_ok s = ok true ∧
      m.solvency_phase_ok s = ok true) ↔
      Interface.AccountChecks.SolvencyOk (m.fields s) = true := by
  rw [h.solvency_scalars_ok, h.solvency_uninitialized_ok, h.solvency_funded_ok,
    h.solvency_side_ok, h.solvency_secure_ok, h.solvency_capacity_ok, h.solvency_phase_ok,
    solvencyOk_eq_helpers]
  simp only [Result.ok.injEq, Bool.and_eq_true, and_assoc]

/-! ## A concrete account, and the accounts each specification refuses -/

/-- A joint observation with every field zero. -/
def zeroObservation : Interface.SolvencyCodec.JoFields where
  joint_observation_hash := Array.repeat 32#usize 0#u8
  ordinary_config_revision := 0#u64
  ordinary_snapshot_revision := 0#u64
  ordinary_twap_revision := 0#u64
  ordinary_observation_slot := 0#u64
  ordinary_valid_until_slot := 0#u64
  ordinary_publish_time := 0#i64
  ordinary_point_price := 0#u64
  collateral_revision := 0#u64
  collateral_input0_snapshot_revision := 0#u64
  collateral_input1_snapshot_revision := 0#u64
  collateral_observation_slot0 := 0#u64
  collateral_observation_slot1 := 0#u64
  collateral_valid_until_slot := 0#u64
  collateral_p_lo_q64 := 0#u128
  collateral_p_hi_q64 := 0#u128
  normalized_cap_quote_e6 := 0#u64
  represented_funding_revision := 0#u64
  acceptance_slot := 0#u64
  joint_valid_until_slot := 0#u64
  collateral_materialization_slot := 0#u64
  accepted_feed_oi_revision := 0#u64
  via_ordered_input_hash := Array.repeat 32#usize 0#u8

/-- An `Uninitialized` (status 0), `Inactive` (phase 0) account with every field zero and no
    funded loss part, side aggregates, secure reference or closeout capacity. -/
def zeroAccount : Interface.SolvencyCodec.Fields where
  status := 0#u8
  bump := 0#u8
  market := Array.repeat 32#usize 0#u8
  market_incarnation := 0#u64
  collateral_descriptor := Array.repeat 32#usize 0#u8
  descriptor_hash := Array.repeat 32#usize 0#u8
  market_margin := Array.repeat 32#usize 0#u8
  open_positive_liability_upper_quote_e6 := 0#u64
  terminal_positive_quote_e6_total := 0#u64
  terminal_asset_quote_e6 := 0#u64
  terminal_h_q64 := 0#u128
  terminal_p_lo_q64 := 0#u128
  terminal_p_hi_q64 := 0#u128
  position_obligation_count := 0#u32
  phase := 0#u8
  transition_nonce := 0#u64
  solvency_revision := 0#u64
  last_joint_observation := zeroObservation
  funding_state_revision := 0#u64
  cumulative_funding_index_q64_64 := 0#i128
  last_funding_accrual_slot := 0#u64
  funding_index_pre_division_remainder := 0#i16
  terminal_funding_frozen_at_slot := 0#u64
  gross_floor_normalized_base_q64 := 0#u128
  gross_abs_entry_quote_notional := 0#u64
  gross_abs_size_x_funding_checkpoint := Array.repeat 3#usize 0#u64
  funded_loss := none
  side_aggregates := none
  secure_reference := none
  closeout_capacity := none

/-- The zero account passes the seven specifications, hence `SolvencyOk`. -/
theorem solvencyOk_zeroAccount : Interface.AccountChecks.SolvencyOk zeroAccount = true := by
  decide

/-- `scalarsOk` refuses a funding remainder of 9000, outside `-8999..=8999`. -/
theorem scalarsOk_rejects_remainder :
    scalarsOk { zeroAccount with funding_index_pre_division_remainder := 9000#i16 } = false := by
  decide

/-- `uninitializedOk` refuses an `Uninitialized` account with a transition nonce of 1. -/
theorem uninitializedOk_rejects_nonce :
    uninitializedOk { zeroAccount with transition_nonce := 1#u64 } = false := by
  decide

/-- `fundedOk` refuses an `Uninitialized` account whose funded loss part has a remaining amount
    of 1. -/
theorem fundedOk_rejects_remaining :
    fundedOk { zeroAccount with funded_loss := some ⟨1#u64, 0#u128⟩ } = false := by
  decide

/-- `sideOk` refuses side aggregates with a zero long floor and a long entry maximum of 1. -/
theorem sideOk_rejects_entry_max :
    sideOk { zeroAccount with side_aggregates := some ⟨0#u128, 0#u64, 1#u64⟩ } = false := by
  decide

/-- `secureOk` refuses a secure reference on an account without a funded loss part. -/
theorem secureOk_rejects_unfunded :
    secureOk { zeroAccount with secure_reference := some ⟨false, 0#u128, 0#u64, 0#i64⟩ } =
      false := by
  decide

/-- `capacityOk` refuses a closeout capacity on an account that is not `Live`. -/
theorem capacityOk_rejects_not_live :
    capacityOk { zeroAccount with
      closeout_capacity := some ⟨false, 0#u64, 1#u64, 0#u64, Array.repeat 32#usize 1#u8, 1#u64⟩ } =
      false := by
  decide

/-- `phaseOk` refuses an `Uninitialized` account in the `Collecting` phase (1). -/
theorem phaseOk_rejects_collecting :
    phaseOk { zeroAccount with phase := 1#u8 } = false := by
  decide

end Headline.SolvencyHelpers
