/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic

/-!
# Interface of the plan appliers of the exit paths

The plan appliers of the exit paths at the program candidate d8a4d29f, on the extraction of
`Interface/Incentive.lean`: `apply_live_close_full_margin_plan` (close.rs:389),
`apply_live_close_full_position_plan` (close.rs:428), `apply_terminal_collect_margin_plan_vnext`
(terminal.rs:221), `apply_terminal_collect_bucket_plan_vnext` (terminal.rs:234),
`apply_terminal_collect_position_plan_vnext` (terminal.rs:246),
`apply_terminal_collect_solvency_plan_vnext` (terminal.rs:273),
`apply_terminal_finalize_margin_plan_vnext` (terminal.rs:574),
`apply_terminal_finalize_position_plan_vnext` (terminal.rs:609) and
`apply_terminal_finalize_solvency_plan_vnext` (terminal.rs:627). Each one returns an account with
fields written from a plan. The accounts are abstract and written through setters, which the
Instance sets to the Rust struct update of the fields named in each setter; the plans are read
through the fields the appliers read.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ExitApply

/-- The extracted appliers, the account and plan types, the plan fields they read, and the
    setters. -/
structure Model where
  Margin : Type
  Bucket : Type
  Position : Type
  Solvency : Type
  Status : Type
  Liability : Type
  FundedLoss : Type
  LivePlan : Type
  CollectPlan : Type
  FinalizePlan : Type
  /-- `MarketMarginVNext::allocated_user_atoms_total`. -/
  allocated_user_atoms_total : Margin → Std.U64
  /-- `PositionVNext::forced_close_kind`. -/
  forced_close_kind : Position → Std.U8
  /-- `PositionVNext::episode_pending`. -/
  episode_pending : Position → Std.U8
  /-- The fields of `LiveCloseFullApplyPlan` the appliers read. -/
  live_backing : LivePlan → Std.U64
  live_claims : LivePlan → Std.U64
  live_margin_revision : LivePlan → Std.U64
  live_allocated : LivePlan → Std.U64
  live_bad_debt : LivePlan → Std.U64
  live_status : LivePlan → Status
  live_final_nonce : LivePlan → Std.U64
  live_position_revision : LivePlan → Std.U64
  /-- The fields of `TerminalCollectApplyPlanVNext` the appliers read. -/
  collect_backing : CollectPlan → Std.U64
  collect_claims : CollectPlan → Std.U64
  collect_margin_revision : CollectPlan → Std.U64
  collect_allocated : CollectPlan → Std.U64
  collect_bad_debt : CollectPlan → Std.U64
  collect_free : CollectPlan → Std.U64
  collect_bucket_revision : CollectPlan → Std.U64
  collect_reward_revision : CollectPlan → Std.U64
  collect_gross_credit : CollectPlan → Std.U64
  collect_terminal_nonce : CollectPlan → Std.U64
  collect_position_revision : CollectPlan → Std.U64
  collect_liability : CollectPlan → Liability
  collect_terminal_total : CollectPlan → Std.U64
  collect_solvency_revision : CollectPlan → Std.U64
  collect_funded_loss : CollectPlan → FundedLoss
  /-- The fields of `TerminalFinalizeApplyPlanVNext` the appliers read. -/
  finalize_backing : FinalizePlan → Std.U64
  finalize_claims : FinalizePlan → Std.U64
  finalize_margin_revision : FinalizePlan → Std.U64
  finalize_bad_debt : FinalizePlan → Std.U64
  finalize_final_nonce : FinalizePlan → Std.U64
  finalize_position_revision : FinalizePlan → Std.U64
  finalize_terminal_total : FinalizePlan → Std.U64
  finalize_solvency_revision : FinalizePlan → Std.U64
  /-- Writes `backing_atoms`, `atom_claims_payable_total`, `market_revision`,
      `allocated_user_atoms_total` and `bad_debt_quote_e6`, in this order. -/
  setMargin : Margin → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Margin
  /-- Writes `free_atoms` and `bucket_revision`, and sets `allocated_atoms` and
      `open_unsettled_count` to 0. -/
  setBucket : Bucket → Std.U64 → Std.U64 → Bucket
  /-- Writes `status`, `final_nonce` and `position_revision`, and clears the size, entry price,
      entry notional, pnl remainder, funding checkpoint and remainder, allocated atoms, reward
      revision, terminal gross credit, trading session, authorization lane, lane sequence and lane
      id, forced-close kind, beneficiary and reward flag (0, zero bytes, `false`). -/
  clearPosition : Position → Status → Std.U64 → Std.U64 → Position
  /-- Sets `status` to `Collected`, writes `terminal_gross_credit_quote_e6`,
      `terminal_transition_nonce` and `position_revision`, and clears the size, entry price, entry
      notional, pnl remainder, funding checkpoint and remainder, allocated atoms, trading session,
      authorization lane, lane sequence and lane id; given `true`, it also writes
      `forced_close_reward_revision` and sets `forced_close_reward_accrued` to `true`. The
      arguments are the flag, the reward revision, the gross credit, the terminal nonce and the
      revision. -/
  collectPosition : Position → Bool → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Position
  /-- Sets `status` to `Finalized`, writes `final_nonce` and `position_revision`, and sets
      `terminal_gross_credit_quote_e6` to 0; given `true`, it also clears the reward revision,
      the forced-close kind, beneficiary and reward flag. -/
  finalizePosition : Position → Bool → Std.U64 → Std.U64 → Position
  /-- Writes the six fields of a live liability candidate (open positive liability, obligation
      count, gross floor base, gross entry notional, gross size times funding checkpoint, side
      aggregates), then `terminal_positive_quote_e6_total`, `solvency_revision` and
      `funded_loss`. -/
  setSolvency : Solvency → Liability → Std.U64 → Std.U64 → FundedLoss → Solvency
  /-- Writes `terminal_positive_quote_e6_total` and `solvency_revision`. -/
  setSolvencyFinal : Solvency → Std.U64 → Std.U64 → Solvency
  apply_live_close_full_margin_plan : Margin → LivePlan → Result Margin
  apply_live_close_full_position_plan : Position → LivePlan → Result Position
  apply_terminal_collect_margin_plan_vnext : Margin → CollectPlan → Result Margin
  apply_terminal_collect_bucket_plan_vnext : Bucket → CollectPlan → Result Bucket
  apply_terminal_collect_position_plan_vnext : Position → CollectPlan → Result Position
  apply_terminal_collect_solvency_plan_vnext : Solvency → CollectPlan → Result Solvency
  apply_terminal_finalize_margin_plan_vnext : Margin → FinalizePlan → Result Margin
  apply_terminal_finalize_position_plan_vnext : Position → FinalizePlan → Result Position
  apply_terminal_finalize_solvency_plan_vnext : Solvency → FinalizePlan → Result Solvency

/-- On every input, each applier returns (no panic, no failed arithmetic check) the account with
    the plan's fields written. The terminal collect of a position also writes the reward revision
    when its forced-close kind is 1; the terminal finalize of a position also clears the
    forced-close fields when no episode is pending (`episode_pending` other than 1). The finalize
    of a margin keeps its allocated atoms. -/
structure Refines (m : Model) : Prop where
  live_margin : ∀ g p, m.apply_live_close_full_margin_plan g p =
    ok (m.setMargin g (m.live_backing p) (m.live_claims p) (m.live_margin_revision p)
      (m.live_allocated p) (m.live_bad_debt p))
  live_position : ∀ x p, m.apply_live_close_full_position_plan x p =
    ok (m.clearPosition x (m.live_status p) (m.live_final_nonce p) (m.live_position_revision p))
  collect_margin : ∀ g p, m.apply_terminal_collect_margin_plan_vnext g p =
    ok (m.setMargin g (m.collect_backing p) (m.collect_claims p) (m.collect_margin_revision p)
      (m.collect_allocated p) (m.collect_bad_debt p))
  collect_bucket : ∀ b p, m.apply_terminal_collect_bucket_plan_vnext b p =
    ok (m.setBucket b (m.collect_free p) (m.collect_bucket_revision p))
  collect_position : ∀ x p, m.apply_terminal_collect_position_plan_vnext x p =
    ok (m.collectPosition x (decide ((m.forced_close_kind x).val = 1)) (m.collect_reward_revision p)
      (m.collect_gross_credit p) (m.collect_terminal_nonce p) (m.collect_position_revision p))
  collect_solvency : ∀ s p, m.apply_terminal_collect_solvency_plan_vnext s p =
    ok (m.setSolvency s (m.collect_liability p) (m.collect_terminal_total p)
      (m.collect_solvency_revision p) (m.collect_funded_loss p))
  finalize_margin : ∀ g p, m.apply_terminal_finalize_margin_plan_vnext g p =
    ok (m.setMargin g (m.finalize_backing p) (m.finalize_claims p) (m.finalize_margin_revision p)
      (m.allocated_user_atoms_total g) (m.finalize_bad_debt p))
  finalize_position : ∀ x p, m.apply_terminal_finalize_position_plan_vnext x p =
    ok (m.finalizePosition x (decide ((m.episode_pending x).val ≠ 1)) (m.finalize_final_nonce p)
      (m.finalize_position_revision p))
  finalize_solvency : ∀ s p, m.apply_terminal_finalize_solvency_plan_vnext s p =
    ok (m.setSolvencyFinal s (m.finalize_terminal_total p) (m.finalize_solvency_revision p))

end Interface.ExitApply
