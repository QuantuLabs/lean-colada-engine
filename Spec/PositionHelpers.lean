/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.AccountChecks

/-!
# The four checks of `PositionVNext::validate_intrinsic`

Hand specification of the four helpers that `PositionVNext::validate_intrinsic`
(`programs/engine/src/state/accounts.rs:986`, program commit 5b65de6c, engine tree 35112c97)
calls in this order: `position_episode_flag_ok` (:1007), `position_episode_ok` (:1020),
`position_forced_ok` (:1039) and `position_open_ok` (:1054); between the second and the third
the function tests `pnl_remainder != 0` itself. Each helper takes the position and answers a
boolean; here each is a function of the position's fields, read as
`Interface.PositionCodec.Fields` (`status` 0 to 5 is `Vacant`, `Initialized`, `Open`,
`Collected`, `Finalized`, `Liquidated`). The four, with the `pnl_remainder` test in its place,
make `Interface.AccountChecks.PositionOk` (`positionOk_eq_helpers`).

Plain Lean; nothing here is extracted. This file does not establish that the extracted helpers
answer these values: that is the statement of `Interface.PositionHelpers`.
-/

@[expose] public section
open Aeneas Aeneas.Std

namespace Spec.PositionHelpers
open Interface.PositionCodec (Fields)
open Interface.AccountChecks (PositionOk)

/-- `position_episode_flag_ok` (accounts.rs:1007): `episode_pending` is 0 or 1, and it is not 0
    only in the statuses `Open`, `Collected`, `Finalized` and `Liquidated` (2 to 5). -/
def episodeFlagOk (f : Fields) : Bool :=
  let inEpisode := (f.status.val == 2 || f.status.val == 3) ||
    (f.status.val == 4 || f.status.val == 5)
  let ep := f.episode_pending.val
  !(decide (ep > 1) || (ep != 0 && !inEpisode))

/-- `position_episode_ok` (accounts.rs:1020): without a pending episode, the closed slot and the
    closed time are zero. With one, the position is refused when the open nonce is zero; when it
    is `Open` with a final or a terminal transition nonce; when it is `Collected` without a
    terminal transition nonce, with a final nonce or without a closed slot; when it is
    `Finalized` or `Liquidated` without a final nonce, or with a terminal transition nonce and no
    closed slot; when it is none of `Collected`, `Finalized`, `Liquidated` and has a closed slot
    or time; when it has a closed time without a closed slot; when it has a closed slot without
    a terminal transition nonce. -/
def episodeOk (f : Fields) : Bool :=
  let isOpen := f.status.val == 2
  let isCollected := f.status.val == 3
  let isFinLiq := f.status.val == 4 || f.status.val == 5
  if f.episode_pending.val == 0 then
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
      (f.terminal_transition_nonce.val == 0 && f.episode_closed_slot.val != 0))

/-- `position_forced_ok` (accounts.rs:1039): the forced close fields are all zero (kind 0, the
    beneficiary 32 zero bytes, reward revision 0, reward not accrued), or they are valid (kind 1
    or 2, a beneficiary that is not 32 zero bytes, kind 1 or the reward not accrued) on a
    position that is `Open` or `Collected`, or `Finalized` with `episode_pending` 1. -/
def forcedOk (f : Fields) : Bool :=
  let z32 := fun (a : Array Std.U8 32#usize) => a.val.all (fun b => b.val == 0)
  let forcedZero := f.forced_close_kind.val == 0 && z32 f.forced_close_beneficiary &&
    f.forced_close_reward_revision.val == 0 && !f.forced_close_reward_accrued
  let forcedValid := (f.forced_close_kind.val == 1 || f.forced_close_kind.val == 2) &&
    !z32 f.forced_close_beneficiary &&
    (f.forced_close_kind.val == 1 || !f.forced_close_reward_accrued)
  forcedZero || (forcedValid && ((f.status.val == 2 || f.status.val == 3) ||
    (f.status.val == 4 && f.episode_pending.val == 1)))

/-- `position_open_ok` (accounts.rs:1054): an `Open` position is refused when its signed size is
    0 or `i64::MIN`, its entry price is 0, its entry notional is not the absolute size, its
    funding checkpoint is `i128::MIN`, its funding remainder is not in `0..2^64` or not below the
    absolute size (`u64::try_from` and the comparison), its trading session or its authorization
    lane is 32 zero bytes, or the two are equal. Any other position passes exactly when its
    locator (session, lane, lane sequence, lane id) and its funding remainder are zero. -/
def openOk (f : Fields) : Bool :=
  let z32 := fun (a : Array Std.U8 32#usize) => a.val.all (fun b => b.val == 0)
  if f.status.val == 2 then
    !(f.signed_size_quote_e6.val == 0 || f.signed_size_quote_e6.val == -2 ^ 63 ||
      f.entry_price_parent_mantissa.val == 0 ||
      f.entry_notional_quote_e6.val != f.signed_size_quote_e6.val.natAbs ||
      f.funding_checkpoint.val == -2 ^ 127 ||
      !(decide (0 ≤ f.funding_remainder.val) && decide (f.funding_remainder.val < 2 ^ 64) &&
        decide (f.funding_remainder.val < (f.signed_size_quote_e6.val.natAbs : Int))) ||
      z32 f.trading_session || z32 f.authorization_lane ||
      f.trading_session.val.map (·.val) == f.authorization_lane.val.map (·.val))
  else
    (z32 f.trading_session && z32 f.authorization_lane &&
      f.authorization_lane_sequence.val == 0 && f.authorization_lane_id.val == 0) &&
    f.funding_remainder.val == 0

/-- The test of `PositionVNext::validate_intrinsic`, `Interface.AccountChecks.PositionOk`, is the
    conjunction of the four helpers' specifications with the `pnl_remainder` test between the
    second and the third, in the order of the Rust. -/
theorem positionOk_eq_helpers (f : Fields) :
    PositionOk f = (episodeFlagOk f && episodeOk f && f.pnl_remainder.val == 0 && forcedOk f &&
      openOk f) := rfl

end Spec.PositionHelpers
