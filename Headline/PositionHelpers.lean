/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.PositionHelpers

/-!
# Headline theorems on the four checks of `PositionVNext::validate_intrinsic`

From `Interface.PositionHelpers`: the helpers `position_episode_flag_ok`, `position_episode_ok`,
`position_forced_ok` and `position_open_ok` (`programs/engine/src/state/accounts.rs:1007-1075`,
program commit 5b65de6c) return on every position, and all four answer `true` on a position
whose `pnl_remainder` is zero exactly when its fields pass `Interface.AccountChecks.PositionOk`,
the test of `PositionVNext::validate_intrinsic`. A `Vacant` position and an `Open` position pass
all four specifications, and for each specification a concrete position it refuses is given.

The statements hold of any model that satisfies `Interface.PositionHelpers.Refines`; this file
does not establish that the extraction does.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.PositionHelpers
open Interface.PositionHelpers Spec.PositionHelpers

variable {m : Model}

/-- None of the four helpers panics: each returns a boolean on every position. -/
theorem helpers_return (h : Refines m) (s : m.S) :
    (∃ b, m.position_episode_flag_ok s = ok b) ∧ (∃ b, m.position_episode_ok s = ok b) ∧
      (∃ b, m.position_forced_ok s = ok b) ∧ (∃ b, m.position_open_ok s = ok b) :=
  ⟨⟨_, h.position_episode_flag_ok s⟩, ⟨_, h.position_episode_ok s⟩,
    ⟨_, h.position_forced_ok s⟩, ⟨_, h.position_open_ok s⟩⟩

/-- The four helpers all answer `true` on a position whose `pnl_remainder` is zero exactly when
    its fields pass `PositionOk`, the test of `PositionVNext::validate_intrinsic`. -/
theorem helpers_true_iff_positionOk (h : Refines m) (s : m.S) :
    (m.position_episode_flag_ok s = ok true ∧ m.position_episode_ok s = ok true ∧
      (m.fields s).pnl_remainder.val = 0 ∧ m.position_forced_ok s = ok true ∧
      m.position_open_ok s = ok true) ↔
      Interface.AccountChecks.PositionOk (m.fields s) = true := by
  rw [h.position_episode_flag_ok, h.position_episode_ok, h.position_forced_ok,
    h.position_open_ok, positionOk_eq_helpers]
  simp only [Result.ok.injEq, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-! ## Concrete positions, and the positions each specification refuses -/

/-- A `Vacant` (status 0) position with every field zero. -/
def zeroPosition : Interface.PositionCodec.Fields where
  status := 0#u8
  bump := 0#u8
  market := Array.repeat 32#usize 0#u8
  market_incarnation := 0#u64
  collateral_descriptor := Array.repeat 32#usize 0#u8
  descriptor_hash := Array.repeat 32#usize 0#u8
  trader_root := Array.repeat 32#usize 0#u8
  epoch := 0#u64
  signed_size_quote_e6 := 0#i64
  entry_price_parent_mantissa := 0#u64
  entry_notional_quote_e6 := 0#u64
  pnl_remainder := 0#i128
  episode_closed_slot := 0#u64
  episode_closed_unix_ts := 0#i64
  funding_checkpoint := 0#i128
  funding_remainder := 0#i128
  allocated_atoms := 0#u64
  locked_fee_bps := 0#u16
  initial_margin_bps := 0#u16
  locked_min_pnl_for_fee_quote_e6 := 0#u64
  forced_close_reward_revision := 0#u64
  terminal_gross_credit_quote_e6 := 0#u64
  open_nonce := 0#u64
  final_nonce := 0#u64
  terminal_transition_nonce := 0#u64
  position_revision := 0#u64
  trading_session := Array.repeat 32#usize 0#u8
  authorization_lane := Array.repeat 32#usize 0#u8
  authorization_lane_sequence := 0#u64
  authorization_lane_id := 0#u16
  episode_pending := 0#u8
  forced_close_kind := 0#u8
  forced_close_beneficiary := Array.repeat 32#usize 0#u8
  forced_close_reward_accrued := false

/-- An `Open` (status 2) position of signed size 5 at entry price 1, entry notional 5, funding
    remainder 4, trading session 32 bytes 1 and authorization lane 32 bytes 2; every other field
    as in `zeroPosition`. -/
def openPosition : Interface.PositionCodec.Fields :=
  { zeroPosition with
    status := 2#u8
    signed_size_quote_e6 := 5#i64
    entry_price_parent_mantissa := 1#u64
    entry_notional_quote_e6 := 5#u64
    funding_remainder := 4#i128
    trading_session := Array.repeat 32#usize 1#u8
    authorization_lane := Array.repeat 32#usize 2#u8 }

/-- The zero position passes the four specifications, hence `PositionOk`. -/
theorem positionOk_zeroPosition :
    Interface.AccountChecks.PositionOk zeroPosition = true := by
  decide

/-- The `Open` position passes the four specifications, hence `PositionOk`. -/
theorem positionOk_openPosition :
    Interface.AccountChecks.PositionOk openPosition = true := by
  decide

/-- `episodeFlagOk` refuses an `episode_pending` of 2. -/
theorem episodeFlagOk_rejects_two :
    episodeFlagOk { zeroPosition with episode_pending := 2#u8 } = false := by
  decide

/-- `episodeFlagOk` refuses a pending episode on a `Vacant` position. -/
theorem episodeFlagOk_rejects_vacant :
    episodeFlagOk { zeroPosition with episode_pending := 1#u8 } = false := by
  decide

/-- `episodeOk` refuses a closed slot without a pending episode. -/
theorem episodeOk_rejects_closed_slot :
    episodeOk { zeroPosition with episode_closed_slot := 1#u64 } = false := by
  decide

/-- `forcedOk` refuses a forced close of kind 1 whose beneficiary is 32 zero bytes. -/
theorem forcedOk_rejects_zero_beneficiary :
    forcedOk { zeroPosition with forced_close_kind := 1#u8 } = false := by
  decide

/-- `openOk` refuses a funding remainder equal to the absolute size on an `Open` position. -/
theorem openOk_rejects_remainder_at_size :
    openOk { openPosition with funding_remainder := 5#i128 } = false := by
  decide

/-- `openOk` refuses a nonzero funding remainder on a `Vacant` position. -/
theorem openOk_rejects_vacant_remainder :
    openOk { zeroPosition with funding_remainder := 1#i128 } = false := by
  decide

end Headline.PositionHelpers
