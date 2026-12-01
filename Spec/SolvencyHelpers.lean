/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.AccountChecks

/-!
# The seven checks of `MarketSolvencyVNext::validate_intrinsic`

Hand specification of the seven helpers that `MarketSolvencyVNext::validate_intrinsic`
(`programs/engine/src/state/accounts.rs:665`, program commit 5b65de6c, engine tree 35112c97)
calls in this order: `solvency_scalars_ok` (:762), `solvency_uninitialized_ok` (:776),
`solvency_funded_ok` (:798), `solvency_side_ok` (:810), `solvency_secure_ok` (:824),
`solvency_capacity_ok` (:839) and `solvency_phase_ok` (:851). Each takes the account and answers
a boolean; here each is a function of the account's fields, read as
`Interface.SolvencyCodec.Fields` (`status` 0, 1, 2 is `Uninitialized`, `Live`, `Terminal`;
`phase` 0, 1, 2 is `Inactive`, `Collecting`, `ClaimsReady`). The conjunction of the seven, in
this order, is `Interface.AccountChecks.SolvencyOk` (`solvencyOk_eq_helpers`).

Plain Lean; nothing here is extracted. This file does not establish that the extracted helpers
answer these values: that is the statement of `Interface.SolvencyHelpers`.
-/

@[expose] public section

namespace Spec.SolvencyHelpers
open Interface.SolvencyCodec (Fields)
open Interface.AccountChecks (joZeroB SolvencyOk)

/-- `solvency_scalars_ok` (accounts.rs:762): the funding remainder is in `-8999..=8999`, the
    cumulative funding index is not `i128::MIN`, the joint observation is all zero exactly when
    the status is `Uninitialized`, and a joint observation that is not all zero represents the
    account's funding state revision. -/
def scalarsOk (f : Fields) : Bool :=
  (decide (-8999 ≤ f.funding_index_pre_division_remainder.val) &&
    decide (f.funding_index_pre_division_remainder.val ≤ 8999) &&
    f.cumulative_funding_index_q64_64.val != -2 ^ 127) &&
  (joZeroB f.last_joint_observation == (f.status.val == 0)) &&
  (joZeroB f.last_joint_observation ||
    f.last_joint_observation.represented_funding_revision.val == f.funding_state_revision.val)

/-- `solvency_uninitialized_ok` (accounts.rs:776): an `Uninitialized` account has every
    liability, terminal, revision, funding and gross field zero, the three limbs of
    `gross_abs_size_x_funding_checkpoint` included; any other status passes. -/
def uninitializedOk (f : Fields) : Bool :=
  !(f.status.val == 0) || (f.open_positive_liability_upper_quote_e6.val == 0 &&
    f.terminal_positive_quote_e6_total.val == 0 && f.terminal_asset_quote_e6.val == 0 &&
    f.terminal_h_q64.val == 0 && f.terminal_p_lo_q64.val == 0 && f.terminal_p_hi_q64.val == 0 &&
    f.position_obligation_count.val == 0 && f.transition_nonce.val == 0 &&
    f.solvency_revision.val == 0 && f.funding_state_revision.val == 0 &&
    f.cumulative_funding_index_q64_64.val == 0 && f.last_funding_accrual_slot.val == 0 &&
    f.funding_index_pre_division_remainder.val == 0 &&
    f.terminal_funding_frozen_at_slot.val == 0 &&
    f.gross_floor_normalized_base_q64.val == 0 && f.gross_abs_entry_quote_notional.val == 0 &&
    f.gross_abs_size_x_funding_checkpoint.val.all (fun l => l.val == 0))

/-- `solvency_funded_ok` (accounts.rs:798): without a funded loss part, `true`; with one, it is
    refused when the account is `Uninitialized` with a nonzero remaining or spent amount, when the
    gross absolute entry notional exceeds the remaining amount, or when the account is `Live` with
    an open liability upper bound other than the gross absolute entry notional. -/
def fundedOk (f : Fields) : Bool :=
  match f.funded_loss with
  | none => true
  | some x => !((f.status.val == 0 &&
        (x.remaining_quote_e6.val != 0 || x.spent_quote_e6.val != 0)) ||
      decide (f.gross_abs_entry_quote_notional.val > x.remaining_quote_e6.val) ||
      (f.status.val == 1 &&
        f.open_positive_liability_upper_quote_e6.val != f.gross_abs_entry_quote_notional.val))

/-- `solvency_side_ok` (accounts.rs:810): without side aggregates, `true`; with them, they are
    refused next to a funded loss part, when "no position obligation" differs from "both side
    aggregates zero", when the long floor exceeds the gross floor, when the short notional exceeds
    the gross notional, or when the long floor is zero and the long entry maximum is not. -/
def sideOk (f : Fields) : Bool :=
  match f.side_aggregates with
  | none => true
  | some d => !(f.funded_loss.isSome ||
      ((f.position_obligation_count.val == 0) !=
        (d.long_floor_normalized_base_q64.val == 0 &&
          d.short_abs_entry_quote_notional.val == 0)) ||
      decide (d.long_floor_normalized_base_q64.val > f.gross_floor_normalized_base_q64.val) ||
      decide (d.short_abs_entry_quote_notional.val > f.gross_abs_entry_quote_notional.val) ||
      (d.long_floor_normalized_base_q64.val == 0 && d.long_entry_max.val != 0))

/-- `solvency_secure_ok` (accounts.rs:824): without a secure reference, `true`; with one, it is
    refused without a funded loss part, when "the account is `Uninitialized`" differs from "the
    reference, slot and time are zero", or, when they are not zero, for a reference outside
    `SECURE_ONE_Q32..=SECURE_P_MAX_Q32` (`2^32` to `(2^64 - 1) * 2^32`, `secure.rs:13-14`) or a
    slot after the joint observation's acceptance slot. -/
def secureOk (f : Fields) : Bool :=
  match f.secure_reference with
  | none => true
  | some r =>
    let zero := r.ref_q32.val == 0 && r.slot.val == 0 && r.unix.val == 0
    !(f.funded_loss.isNone || ((f.status.val == 0) != zero) ||
      (!zero && (!(decide (2 ^ 32 ≤ r.ref_q32.val) &&
          decide (r.ref_q32.val ≤ (2 ^ 64 - 1) * 2 ^ 32)) ||
        decide (r.slot.val > f.last_joint_observation.acceptance_slot.val))))

/-- `solvency_capacity_ok` (accounts.rs:839): without a closeout capacity, `true`; with one, it
    is refused unless the account is `Live`, the source margin revision is not zero, the source
    solvency revision is below the account's solvency revision, the observation hash is not 32
    zero bytes and the acceptance slot is not zero. -/
def capacityOk (f : Fields) : Bool :=
  match f.closeout_capacity with
  | none => true
  | some c => !(!(f.status.val == 1) || c.source_margin_revision.val == 0 ||
      decide (c.source_solvency_revision.val ≥ f.solvency_revision.val) ||
      c.observation_hash.val.all (fun b => b.val == 0) || c.acceptance_slot.val == 0)

/-- `solvency_phase_ok` (accounts.rs:851): the `match` on the status, the phase and
    "`terminal_funding_frozen_at_slot` is not zero", with the arms of the Rust; every other
    combination is refused. -/
def phaseOk (f : Fields) : Bool :=
  match f.status.val, f.phase.val, f.terminal_funding_frozen_at_slot.val != 0 with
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
      !f.gross_abs_size_x_funding_checkpoint.val.all (fun l => l.val == 0))
  | _, _, _ => false

/-- The test of `MarketSolvencyVNext::validate_intrinsic`, `Interface.AccountChecks.SolvencyOk`,
    is the conjunction of the seven helpers' specifications, in the order of the calls. -/
theorem solvencyOk_eq_helpers (f : Fields) :
    SolvencyOk f = (scalarsOk f && uninitializedOk f && fundedOk f && sideOk f && secureOk f &&
      capacityOk f && phaseOk f) := rfl

end Spec.SolvencyHelpers
