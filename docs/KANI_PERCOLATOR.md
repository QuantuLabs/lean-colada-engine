# Kani harnesses of the Percolator engine, restated in Lean

**147 harnesses: 68 proven for every value, 10 proven under a stated hypothesis, 24 partly proven, 4 restated (the harness's expected value holds only within its bounds), 41 open.**

Source: `percolator/tests/kani.rs` of the public crate `colada-engine` at commit 5a45cbd, harnesses
numbered in file order (each `#[kani::proof]`; the line is the line of its `fn`). Every Lean theorem
below is about the executable state-machine model in `ColadaEngine/Percolator/` that the trace
replay runs, for every `MAX_ACCOUNTS` and every value: Kani's search bounds are dropped. Every cited
theorem name exists in this tree (checked by `grep` over `ColadaEngine/`); `./scripts/check.sh`
builds all of them. Per-harness detail (assumptions dropped, assumptions kept, statements tried for
the open ones) is in `docs/scope/{p,p2,q,q2,q3,r,r2,r3}.md`.

Status meanings:
- `proven for every value`: the harness's assertions, for every input, with at most the preconditions
  the Rust itself enforces or the harness's own setting (named in the scope file).
- `proven under a stated hypothesis`: as above, with one extra hypothesis named in the Note.
- `partly proven`: the Note says which half is proven; the rest is open.
- `restated: …`: the harness's expected value is computed with a formula that only fits its bounded
  inputs; the Note gives the corrected Lean statement, proven for every value.
- `open`: no theorem settles the harness as stated; related theorems are listed when they exist.

| # | Harness | kani.rs line | Lean theorem(s) (file under `ColadaEngine/`) | Status | Note |
|---|---|---|---|---|---|
| 1 | `fast_i2_deposit_preserves_conservation` | kani.rs:601 | `deposit_consAt` (Percolator/Proofs/Trading.lean) | proven under a stated hypothesis | hypothesis: the account's capital ≤ `c_tot` and positive PnL ≤ `pnl_pos_tot` (aggregate exactness) |
| 2 | `fast_i2_withdraw_preserves_conservation` | kani.rs:625 | — | open |  |
| 3 | `i5_warmup_determinism` | kani.rs:662 | — | open | not restated: compares a pure function with itself, true by construction in Lean |
| 4 | `i5_warmup_monotonicity` | kani.rs:691 | `i5_warmup_monotonicity` (Percolator/Kani/Part1b.lean) | proven for every value |  |
| 5 | `i5_warmup_bounded_by_pnl` | kani.rs:724 | `i5_warmup_bounded_by_pnl` (Percolator/Kani/Part1b.lean) | proven for every value |  |
| 6 | `i7_user_isolation_deposit` | kani.rs:760 | `deposit_frame` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 7 | `i7_user_isolation_withdrawal` | kani.rs:804 | `withdraw_frame` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 8 | `i8_equity_with_positive_pnl` | kani.rs:852 | `i8_equity_with_positive_pnl` (Percolator/Kani/Part1c.lean); `account_equity_exact` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 9 | `i8_equity_with_negative_pnl` | kani.rs:874 | `i8_equity_with_negative_pnl` (Percolator/Kani/Part1c.lean); `account_equity_exact` (Percolator/Kani/Part1c.lean) | restated: the harness's expected value holds only within its bounds | corrected statement: `account_equity_exact`: equity = capital + pnl computed without the i128 cast of the harness's expected value |
| 10 | `withdrawal_requires_sufficient_balance` | kani.rs:910 | `withdraw_frame` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 11 | `pnl_withdrawal_requires_warmup` | kani.rs:936 | `nothing_vests_at_start` (Percolator/Kani/Part1b.lean) | partly proven | proven: first half (nothing vests at the start); the refused withdrawal is open |
| 12 | `saturating_arithmetic_prevents_overflow` | kani.rs:979 | `saturating_add_ge` (Percolator/Kani/Part1a.lean); `saturating_sub_le` (Percolator/Kani/Part1a.lean) | proven for every value |  |
| 13 | `zero_pnl_withdrawable_is_zero` | kani.rs:1002 | `withdrawable_zero_of_nonpos` (Percolator/Kani/Part1b.lean) | proven for every value |  |
| 14 | `negative_pnl_withdrawable_is_zero` | kani.rs:1017 | `withdrawable_zero_of_nonpos` (Percolator/Kani/Part1b.lean) | proven for every value |  |
| 15 | `funding_p1_settlement_idempotent` | kani.rs:1039 | `touch_account_idempotent` (Percolator/Proofs/Keeper.lean) | proven for every value |  |
| 16 | `funding_p2_never_touches_principal` | kani.rs:1086 | `funding_never_touches_principal` (Percolator/Kani/Part1d.lean) | proven for every value |  |
| 17 | `funding_p3_bounded_drift_between_opposite_positions` | kani.rs:1121 | `funding_payment_bounds` (Percolator/Proofs/Keeper.lean); `funding_zero_sum` (Percolator/Proofs/Keeper.lean) | proven for every value |  |
| 18 | `funding_p4_settle_before_position_change` | kani.rs:1175 | `touch_account_snapshot` (Percolator/Kani/Part1P2c.lean) | proven for every value |  |
| 19 | `funding_p5_bounded_operations_no_overflow` | kani.rs:1221 | — | open |  |
| 20 | `funding_zero_position_no_change` | kani.rs:1269 | `funding_zero_position_no_change` (Percolator/Kani/Part1d.lean) | proven for every value |  |
| 21 | `proof_warmup_slope_nonzero_when_positive_pnl` | kani.rs:1307 | `warmup_slope_floor` (Percolator/Kani/Part1b.lean) | proven for every value |  |
| 22 | `fast_frame_touch_account_only_mutates_one_account` | kani.rs:1346 | `touch_account_frame` (Percolator/Kani/Part1d.lean, Percolator/Kani/Part3c.lean) | proven for every value |  |
| 23 | `fast_frame_deposit_only_mutates_one_account_vault_and_warmup` | kani.rs:1410 | `deposit_frame` (Percolator/Kani/Part1c.lean) | partly proven | proven: frame proven; Kani's "insurance unchanged" holds only with the zero maintenance fee of `test_params`, not stated |
| 24 | `fast_frame_withdraw_only_mutates_one_account_vault_and_warmup` | kani.rs:1455 | `withdraw_frame` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 25 | `fast_frame_execute_trade_only_mutates_two_accounts` | kani.rs:1502 | — | open |  |
| 26 | `fast_frame_settle_warmup_only_mutates_one_account_and_warmup_globals` | kani.rs:1565 | `settle_warmup_frame` (Percolator/Kani/Part1d.lean) | proven for every value |  |
| 27 | `fast_frame_update_warmup_slope_only_mutates_one_account` | kani.rs:1610 | `update_warmup_slope_frame` (Percolator/Kani/Part1b.lean) | proven for every value |  |
| 28 | `fast_valid_preserved_by_deposit` | kani.rs:1664 | `deposit_keeps_valid` (Percolator/Kani/Part1P2d.lean); `deposit_frame` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 29 | `fast_valid_preserved_by_withdraw` | kani.rs:1684 | — | open |  |
| 30 | `fast_valid_preserved_by_execute_trade` | kani.rs:1709 | — | open |  |
| 31 | `fast_valid_preserved_by_settle_warmup_to_capital` | kani.rs:1741 | `settle_warmup_keeps_reserved` (Percolator/Kani/Part1P2d.lean); `settle_warmup_structural` (Percolator/Kani/Part1P2d.lean); `settle_warmup_frame` (Percolator/Kani/Part1d.lean) | proven for every value |  |
| 32 | `fast_valid_preserved_by_top_up_insurance_fund` | kani.rs:1786 | `top_up_preserves_conservation` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 33 | `fast_neg_pnl_settles_into_capital_independent_of_warm_cap` | kani.rs:1819 | `neg_pnl_settles_immediately` (Percolator/Kani/Part1d.lean) | proven for every value |  |
| 34 | `fast_withdraw_cannot_bypass_losses_when_position_zero` | kani.rs:1861 | `withdraw_cannot_bypass_loss` (Percolator/Kani/Part1f.lean); `touch_full_flat_loss` (Percolator/Kani/Part1f.lean) | proven for every value |  |
| 35 | `fast_neg_pnl_after_settle_implies_zero_capital` | kani.rs:1899 | `neg_pnl_settles_immediately` (Percolator/Kani/Part1d.lean) | proven for every value | proven in the stronger form PnL = 0 after settlement (the harness's premise is never reached) |
| 36 | `neg_pnl_settlement_does_not_depend_on_elapsed_or_slope` | kani.rs:1933 | `neg_pnl_settles_immediately` (Percolator/Kani/Part1d.lean) | proven for every value |  |
| 37 | `withdraw_calls_settle_enforces_pnl_or_zero_capital_post` | kani.rs:1979 | `withdraw_leaves_no_loss` (Percolator/Kani/Part1f.lean); `touch_full_pnl_nonneg` (Percolator/Kani/Part1f.lean) | partly proven | proven: Ok path (PnL ≥ 0 after every successful withdrawal); the state after an `Err` is not stated (Solana rolls back) |
| 38 | `fast_maintenance_margin_uses_equity_including_negative_pnl` | kani.rs:2023 | `equity_mtm_exact` (Percolator/Kani/Part1P2b.lean); `maintenance_margin_uses_full_equity` (Percolator/Kani/Part1P2b.lean); `equity_mtm_antitone_in_loss` (Percolator/Kani/Part1P2b.lean) | proven under a stated hypothesis | hypothesis: `hfit`: capital + haircut profit + mark gain ≤ u128::MAX (no saturating add fires) |
| 39 | `fast_account_equity_computes_correctly` | kani.rs:2085 | `account_equity_exact` (Percolator/Kani/Part1c.lean) | restated: the harness's expected value holds only within its bounds | corrected statement: `account_equity_exact`: equity in u128 without the harness's i128 clamp |
| 40 | `withdraw_im_check_blocks_when_equity_after_withdraw_below_im` | kani.rs:2137 | `withdraw_keeps_margin` (Percolator/Kani/Part1f.lean) | proven for every value |  |
| 41 | `neg_pnl_is_realized_immediately_by_settle` | kani.rs:2170 | `neg_pnl_settles_immediately` (Percolator/Kani/Part1d.lean) | proven for every value |  |
| 42 | `proof_fee_credits_never_inflate_from_settle` | kani.rs:2215 | `fee_credits_never_inflate` (Percolator/Kani/Part1P2.lean) | open | related: `fee_credits_never_inflate` holds with `fee · dt < 2^127` kept as a hypothesis |
| 43 | `proof_settle_maintenance_deducts_correctly` | kani.rs:2246 | `settle_maintenance_deducts_exactly` (Percolator/Kani/Part1P2.lean) | open | related: `settle_maintenance_deducts_exactly` holds with `fee · dt < 2^127` kept as a hypothesis |
| 44 | `proof_keeper_crank_advances_slot_monotonically` | kani.rs:2285 | — | open |  |
| 45 | `proof_keeper_crank_best_effort_settle` | kani.rs:2338 | — | open |  |
| 46 | `proof_close_account_requires_flat_and_paid` | kani.rs:2368 | `close_account_requires_flat` (Percolator/Kani/Part1e.lean) | partly proven | proven: failure half; the success half is open |
| 47 | `proof_total_open_interest_initial` | kani.rs:2423 | `new_engine_empty` (Percolator/Kani/Part1e.lean) | proven for every value |  |
| 48 | `proof_require_fresh_crank_gates_stale` | kani.rs:2437 | `require_fresh_crank_gates_stale` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 49 | `proof_stale_crank_blocks_withdraw` | kani.rs:2469 | `stale_crank_blocks_withdraw` (Percolator/Kani/Part1c.lean) | proven for every value |  |
| 50 | `proof_stale_crank_blocks_execute_trade` | kani.rs:2492 | `execute_trade_stale_crank` (Percolator/Kani/Part2.lean) | proven for every value |  |
| 51 | `proof_close_account_rejects_positive_pnl` | kani.rs:2518 | `close_account_rejects_positive_pnl` (Percolator/Kani/Part2.lean); `close_account_ok` (Percolator/Kani/Part2.lean) | proven for every value |  |
| 52 | `proof_close_account_includes_warmed_pnl` | kani.rs:2546 | `close_account_ok` (Percolator/Kani/Part2.lean) | proven for every value |  |
| 53 | `proof_close_account_negative_pnl_written_off` | kani.rs:2596 | `close_account_rejects_negative_pnl` (Percolator/Kani/Part2.lean); `close_account_negative_pnl_written_off` (Percolator/Kani/Part2Q2.lean); `close_account_insolvent_ok_zero` (Percolator/Kani/Part2Q2.lean); `touch_account_full_pnlNonneg` (Percolator/Kani/Part2Q2.lean) | proven for every value |  |
| 54 | `proof_set_risk_reduction_threshold_updates` | kani.rs:2627 | `set_risk_reduction_threshold_frame` (Percolator/Kani/Part2.lean); `set_risk_reduction_threshold_wf` (Percolator/Kani/Part2.lean) | proven for every value |  |
| 55 | `proof_trading_credits_fee_to_user` | kani.rs:2650 | `tradeCommit_fee` (Percolator/Kani/Part2Q2.lean); `tradeLegs_capital` (Percolator/Kani/Part2Q2.lean, Percolator/Proofs/Trading.lean) | partly proven | proven: commit stage; end-to-end open |
| 56 | `proof_keeper_crank_charges_elapsed_slots_without_forgiveness` | kani.rs:2699 | — | open |  |
| 57 | `proof_net_extraction_bounded_with_fee_credits` | kani.rs:2763 | `withdraw_ok` (Percolator/Kani/Part2.lean) | restated: the harness's expected value holds only within its bounds | corrected statement: `withdraw_ok`: payout ≤ capital AFTER settlement (the harness's bound uses the capital read before the call, exact only for its at-oracle trades) |
| 58 | `proof_lq1_liquidation_reduces_oi_and_enforces_safety` | kani.rs:2843 | — | open |  |
| 59 | `proof_lq2_liquidation_preserves_conservation` | kani.rs:2912 | — | open |  |
| 60 | `proof_lq3a_profit_routes_through_adl` | kani.rs:2967 | — | open |  |
| 61 | `proof_lq4_liquidation_fee_paid_to_insurance` | kani.rs:3040 | — | open |  |
| 62 | `proof_keeper_crank_best_effort_liquidation` | kani.rs:3096 | `keeper_crank_best_effort` (Percolator/Kani/Part2Q2b.lean) | partly proven | proven: no `RiskError` from any per-account step; the no-panic half is open |
| 63 | `proof_lq6_n1_boundary_after_liquidation` | kani.rs:3127 | — | open |  |
| 64 | `proof_liq_partial_1_safety_after_liquidation` | kani.rs:3176 | — | open |  |
| 65 | `proof_liq_partial_2_dust_elimination` | kani.rs:3221 | — | open |  |
| 66 | `proof_liq_partial_3_routing_is_complete_via_conservation_and_n1` | kani.rs:3273 | — | open |  |
| 67 | `proof_liq_partial_4_conservation_preservation` | kani.rs:3355 | — | open |  |
| 68 | `proof_liq_partial_deterministic_reaches_target_or_full_close` | kani.rs:3406 | — | open |  |
| 69 | `gc_never_frees_account_with_positive_value` | kani.rs:3459 | `gc_visit_not_queued` (Percolator/Kani/Part2.lean); `gc_scan_spec` (Percolator/Proofs/Accounts.lean); `garbage_collect_dust_inv` (Percolator/Proofs/Accounts.lean) | partly proven | proven: per-slot decision (never queued); the dust slot IS freed is open |
| 70 | `fast_valid_preserved_by_garbage_collect_dust` | kani.rs:3516 | `garbage_collect_dust_inv` (Percolator/Proofs/Accounts.lean) | partly proven | proven: slab part (`garbage_collect_dust_inv`); `closed > 0` and the rest of `valid_state` open |
| 71 | `gc_respects_full_dust_predicate` | kani.rs:3551 | `gc_visit_queued` (Percolator/Kani/Part2.lean) | partly proven | proven: per-slot decision (queued); the final-state half is open |
| 72 | `crank_bounds_respected` | kani.rs:3614 | `keeper_crank_liq_budget` (Percolator/Kani/Part2Q2b.lean); `keeper_crank_gc_budget` (Percolator/Kani/Part2Q2b.lean) | partly proven | proven: the two budget assertions; cursor advance and non-vacuity open |
| 73 | `gc_frees_only_true_dust` | kani.rs:3674 | `gc_visit_not_queued` (Percolator/Kani/Part2.lean); `gc_visit_queued` (Percolator/Kani/Part2.lean) | partly proven | proven: per-slot decision; the dust slot IS freed is open |
| 74 | `withdrawal_maintains_margin_above_maintenance` | kani.rs:3734 | `withdraw_ok` (Percolator/Kani/Part2.lean) | proven for every value |  |
| 75 | `withdrawal_rejects_if_below_initial_margin_at_oracle` | kani.rs:3801 | `withdraw_rejects_below_initial_margin` (Percolator/Kani/Part2.lean) | partly proven | proven: the refusal; the exact error variant is open |
| 76 | `proof_inv_holds_for_new_engine` | kani.rs:3831 | `new_canon_inv` (Percolator/Kani/Part2Q3.lean); `new_canonical_s0_false` (Percolator/Kani/Part2Q3.lean) | proven under a stated hypothesis | hypothesis: `params.max_accounts ≥ MAX_ACCOUNTS` (the S0 clause of Kani's `canonical_inv`) |
| 77 | `proof_inv_preserved_by_add_user` | kani.rs:3857 | `add_account_inv` (Percolator/Proofs/Accounts.lean); `add_user_conservation` (Percolator/Proofs/Accounts.lean); `add_account_canon` (Percolator/Kani/Part2Q3d.lean); `add_account_num_used` (Percolator/Kani/Part2Q3d.lean) | proven for every value |  |
| 78 | `proof_inv_preserved_by_add_lp` | kani.rs:3887 | `add_account_inv` (Percolator/Proofs/Accounts.lean); `add_lp_conservation` (Percolator/Proofs/Accounts.lean); `add_account_canon` (Percolator/Kani/Part2Q3d.lean) | proven for every value |  |
| 79 | `proof_execute_trade_preserves_inv` | kani.rs:3920 | `execute_trade_positions` (Percolator/Proofs/Trading.lean) | partly proven | proven: zero-sum position half; `CanonInv` after a trade open |
| 80 | `proof_execute_trade_conservation` | kani.rs:3986 | `execute_trade_vault` (Percolator/Proofs/Trading.lean) | partly proven | proven: vault unchanged; `c_tot + insurance` non-increasing open |
| 81 | `proof_execute_trade_margin_enforcement` | kani.rs:4036 | `tradeMarginChecks_iff` (Percolator/Proofs/Trading.lean) | partly proven | proven: margin decision level; end-to-end post-trade IM open |
| 82 | `proof_deposit_preserves_inv` | kani.rs:4103 | `deposit_vault` (Percolator/Proofs/Trading.lean); `deposit_consAt` (Percolator/Proofs/Trading.lean) | partly proven | proven: vault + amount and per-account conservation; `canonical_inv` open |
| 83 | `proof_withdraw_preserves_inv` | kani.rs:4140 | `withdrawCommit_canon` (Percolator/Kani/Part2Q3.lean) | open | related: commit step `withdrawCommit_canon` for every state |
| 84 | `proof_add_user_structural_integrity` | kani.rs:4184 | `add_account_inv` (Percolator/Proofs/Accounts.lean); `add_account_num_used` (Percolator/Kani/Part2Q3d.lean); `add_account_canon` (Percolator/Kani/Part2Q3d.lean) | partly proven | proven: count +1 and invariant; "free_head advanced" not restated |
| 85 | `proof_close_account_structural_integrity` | kani.rs:4223 | `close_account_free_head` (Percolator/Kani/Part2.lean); `close_account_spec` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis | hypothesis: `touch_account_full` preserves `SlabInv` and keeps the slot used |
| 86 | `proof_liquidate_preserves_inv` | kani.rs:4282 | — | open |  |
| 87 | `proof_settle_warmup_preserves_inv` | kani.rs:4328 | `settle_warmup_to_capital_perAccount` (Percolator/Kani/Part2Q3b.lean); `settle_warmup_to_capital_conserved` (Percolator/Proofs/Trading.lean) | partly proven | proven: per-account part; `SlabInv` and S0/S4 open |
| 88 | `proof_settle_warmup_negative_pnl_immediate` | kani.rs:4371 | `settleLossCore_negative` (Percolator/Kani/Part2.lean); `settle_warmup_to_capital_negative` (Percolator/Kani/Part2.lean); `settleLossCore_nonneg` (Percolator/Kani/Part2.lean); `settle_warmup_to_capital_perAccount` (Percolator/Kani/Part2Q3b.lean) | partly proven | proven: negative-PnL settlement and per-account part; `SlabInv` open |
| 89 | `proof_keeper_crank_preserves_inv` | kani.rs:4416 | — | open |  |
| 90 | `proof_gc_dust_preserves_inv` | kani.rs:4456 | `garbage_collect_dust_inv` (Percolator/Proofs/Accounts.lean); `garbage_collect_dust_canon` (Percolator/Kani/Part2Q3c.lean) | partly proven | proven: whole `canonical_inv` kept; `freed > 0 → num_used` decreases open |
| 91 | `proof_gc_dust_structural_integrity` | kani.rs:4492 | `garbage_collect_dust_inv` (Percolator/Proofs/Accounts.lean); `garbage_collect_dust_canon` (Percolator/Kani/Part2Q3c.lean) | proven for every value |  |
| 92 | `proof_close_account_preserves_inv` | kani.rs:4521 | `close_account_conservation` (Percolator/Kani/Part2.lean); `close_account_spec` (Percolator/Proofs/Accounts.lean) | partly proven | proven: conservation (given the settlement keeps it); `CanonInv` open |
| 93 | `proof_top_up_insurance_preserves_inv` | kani.rs:4567 | `top_up_insurance_fund_frame` (Percolator/Kani/Part2.lean); `top_up_insurance_fund_conservation` (Percolator/Kani/Part2.lean); `top_up_insurance_fund_ok` (Percolator/Kani/Part2.lean) | proven for every value |  |
| 94 | `proof_sequence_deposit_trade_liquidate` | kani.rs:4614 | — | open |  |
| 95 | `proof_sequence_deposit_crank_withdraw` | kani.rs:4649 | — | open |  |
| 96 | `proof_trade_creates_funding_settled_positions` | kani.rs:4699 | — | open |  |
| 97 | `proof_crank_with_funding_preserves_inv` | kani.rs:4755 | — | open |  |
| 98 | `proof_variation_margin_no_pnl_teleport` | kani.rs:4823 | — | open |  |
| 99 | `proof_trade_pnl_zero_sum` | kani.rs:4917 | `tradeFill_zero_sum` (Percolator/Kani/Part3R2.lean); `tradeFill_at_oracle_zero_sum` (Percolator/Kani/Part3R2.lean); `tradeLegs_pnl` (Percolator/Kani/Part3R2.lean); `tradeCommit_pnl` (Percolator/Kani/Part3R2.lean); `execute_trade_vault` (Percolator/Proofs/Trading.lean) | restated: the harness's expected value holds only within its bounds | corrected statement: `tradeFill_zero_sum`: user + LP deltas = −fee at the commit step (the harness's whole-trade identity needs its no-op settlement state) |
| 100 | `kani_no_teleport_cross_lp_close` | kani.rs:5001 | `execute_trade_keeps_others` (Percolator/Kani/Part3R2b.lean) | proven for every value |  |
| 101 | `kani_rejects_invalid_matcher_output` | kani.rs:5138 | `execute_trade_invalid_error` (Percolator/Kani/Part3b.lean); `opposite_sign_invalid` (Percolator/Kani/Part3b.lean) | proven for every value |  |
| 102 | `kani_cross_lp_close_no_pnl_teleport` | kani.rs:5237 | `execute_trade_keeps_others` (Percolator/Kani/Part3R2b.lean) | proven for every value |  |
| 103 | `proof_haircut_ratio_formula_correctness` | kani.rs:5306 | `haircut_ratio_closed_form` (Percolator/Kani/Part3.lean); `haircut_ratio_le_one` (Percolator/Proofs/Accounts.lean) | proven for every value |  |
| 104 | `proof_effective_equity_with_haircut` | kani.rs:5385 | `effective_pos_pnl_lt_when_underbacked` (Percolator/Kani/Part3.lean); `effective_equity_le` (Percolator/Proofs/Accounts.lean) | proven for every value |  |
| 105 | `proof_principal_protection_across_accounts` | kani.rs:5478 | `settle_warmup_others_fixed` (Percolator/Kani/Part3d.lean); `settle_warmup_pnl_nonneg` (Percolator/Kani/Part1f.lean, Percolator/Kani/Part3e.lean); `settleLossCore_consAt` (Percolator/Proofs/Trading.lean); `warmupConvertCore_consAt` (Percolator/Proofs/Trading.lean) | proven for every value |  |
| 106 | `proof_profit_conversion_payout_formula` | kani.rs:5548 | `settle_warmup_payout` (Percolator/Kani/Part3e.lean); `payout_le` (Percolator/Kani/Part3e.lean); `payout_lt_when_underbacked` (Percolator/Kani/Part3e.lean) | proven for every value |  |
| 107 | `proof_rounding_slack_bound` | kani.rs:5628 | `sum_effective_pos_pnl_le_residual` (Percolator/Kani/Part3.lean); `residual_lt_sum_effective_add_count` (Percolator/Kani/Part3.lean) | open | related: Σ payouts ≤ surplus for every value (`sum_effective_pos_pnl_le_residual`); slack bound with products fitting u128 (`residual_lt_sum_effective_add_count`) |
| 108 | `proof_liveness_after_loss_writeoff` | kani.rs:5691 | `withdraw_flat_live` (Percolator/Kani/Part3R2c.lean); `touch_account_full_flat` (Percolator/Kani/Part3R2c.lean); `withdraw_spec` (Percolator/Proofs/Trading.lean); `withdraw_conserved` (Percolator/Proofs/Trading.lean); `touch_account_full_consAt` (Percolator/Proofs/Trading.lean) | proven for every value |  |
| 109 | `proof_gap1_touch_account_err_no_mutation` | kani.rs:5897 | `touch_account_overflow` (Percolator/Kani/Part3c.lean) | proven for every value |  |
| 110 | `proof_gap1_settle_mark_err_no_mutation` | kani.rs:5957 | `settle_mark_overflow` (Percolator/Kani/Part3d.lean) | proven for every value |  |
| 111 | `proof_gap1_crank_with_fees_preserves_inv` | kani.rs:6019 | — | open |  |
| 112 | `proof_gap2_rejects_overfill_matcher` | kani.rs:6079 | `execute_trade_invalid_error` (Percolator/Kani/Part3b.lean); `overfill_invalid` (Percolator/Kani/Part3b.lean) | proven for every value |  |
| 113 | `proof_gap2_rejects_zero_price_matcher` | kani.rs:6104 | `execute_trade_invalid_error` (Percolator/Kani/Part3b.lean); `zero_price_invalid` (Percolator/Kani/Part3b.lean) | proven for every value |  |
| 114 | `proof_gap2_rejects_max_price_exceeded_matcher` | kani.rs:6129 | `execute_trade_invalid_error` (Percolator/Kani/Part3b.lean); `max_price_plus_one_invalid` (Percolator/Kani/Part3b.lean) | proven for every value |  |
| 115 | `proof_gap2_rejects_extreme_deviation_matcher` | kani.rs:6154 | `execute_trade_invalid_error` (Percolator/Kani/Part3b.lean); `half_price_invalid` (Percolator/Kani/Part3b.lean) | proven for every value |  |
| 116 | `proof_gap2_execute_trade_err_preserves_inv` | kani.rs:6182 | `execute_trade_invalid_error` (Percolator/Kani/Part3b.lean) | proven for every value | true for a trivial reason: the matcher output is validated before any settlement |
| 117 | `proof_gap3_conservation_trade_entry_neq_oracle` | kani.rs:6233 | — | open |  |
| 118 | `proof_gap3_conservation_crank_funding_positions` | kani.rs:6296 | — | open |  |
| 119 | `proof_gap3_multi_step_lifecycle_conservation` | kani.rs:6354 | — | open |  |
| 120 | `proof_gap4_trade_extreme_price_no_panic` | kani.rs:6417 | — | open |  |
| 121 | `proof_gap4_trade_extreme_size_no_panic` | kani.rs:6485 | — | open |  |
| 122 | `proof_gap4_trade_partial_fill_diff_price_no_panic` | kani.rs:6552 | — | open |  |
| 123 | `proof_gap4_margin_extreme_values_no_panic` | kani.rs:6590 | `mark_overflow_never_above` (Percolator/Kani/Part3R3.lean); `account_equity_mtm_le_claims` (Percolator/Kani/Part3R3.lean); `local_effective_pos_pnl_eq` (Percolator/Kani/Part3R3.lean) | proven for every value |  |
| 124 | `proof_gap5_fee_settle_margin_or_err` | kani.rs:6632 | `settle_maintenance_fee_ok_above` (Percolator/Kani/Part3R3b.lean); `settle_maintenance_fee_undercollateralized` (Percolator/Kani/Part3R3b.lean); `settle_maintenance_fee_same_slot` (Percolator/Kani/Part3R3b.lean) | proven for every value | with `dt > 0`, the harness's own setting (`settle_maintenance_fee_same_slot` covers `dt = 0`) |
| 125 | `proof_gap5_fee_credits_trade_then_settle_bounded` | kani.rs:6701 | `settle_maintenance_fee_no_mint` (Percolator/Kani/Part3R3b.lean); `maintenanceFeeCharge_no_mint` (Percolator/Kani/Part3R3b.lean) | open | related: `settle_maintenance_fee_no_mint` (settle half) with `rate · dt < 2^127` kept as a hypothesis |
| 126 | `proof_gap5_fee_credits_saturating_near_max` | kani.rs:6766 | `tradeFee_lt` (Percolator/Kani/Part3R3b.lean); `tradeCommit_fee_credits` (Percolator/Kani/Part3R3b.lean) | partly proven | proven: commit step (credit ≥ before, ≤ i128::MAX); whole `execute_trade` and `canonical_inv` open |
| 127 | `proof_gap5_deposit_fee_credits_conservation` | kani.rs:6819 | `deposit_fee_credits_inv` (Percolator/Proofs/Accounts.lean) | partly proven | proven: conservation; exact vault/insurance/credit deltas open |
| 128 | `proof_set_pnl_maintains_pnl_pos_tot` | kani.rs:6883 | `set_pnl_aggregates` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis | hypothesis: `pnl_pos_tot + max(new, 0) ≤ u128::MAX` |
| 129 | `proof_set_capital_maintains_c_tot` | kani.rs:6915 | `set_capital_aggregates` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis | hypothesis: the increase does not overflow `c_tot` |
| 130 | `proof_force_close_with_set_pnl_preserves_invariant` | kani.rs:6949 | `force_close_aggregates` (Percolator/Kani/Part3.lean) | proven for every value |  |
| 131 | `proof_multiple_force_close_preserves_invariant` | kani.rs:7002 | `force_close_aggregates` (Percolator/Kani/Part3.lean) | proven for every value |  |
| 132 | `proof_haircut_ratio_bounded` | kani.rs:7058 | `haircut_ratio_le_one` (Percolator/Proofs/Accounts.lean) | proven for every value |  |
| 133 | `proof_effective_pnl_bounded_by_actual` | kani.rs:7090 | `effective_pos_pnl_le` (Percolator/Proofs/Accounts.lean) | proven for every value |  |
| 134 | `proof_recompute_aggregates_correct` | kani.rs:7119 | `used_indices_eq_usedSlots` (Percolator/Kani/Part3R3.lean); `recompute_aggregates_correct` (Percolator/Kani/Part3R3.lean); `recompute_aggregates_exact` (Percolator/Kani/Part3R3.lean); `recompute_aggregates_frame` (Percolator/Kani/Part3R3.lean) | proven for every value |  |
| 135 | `proof_NEGATIVE_bypass_set_pnl_breaks_invariant` | kani.rs:7159 | `direct_pnl_write_keeps_aggregates_iff` (Percolator/Kani/Part3.lean) | proven for every value |  |
| 136 | `proof_settle_mark_to_oracle_preserves_inv` | kani.rs:7202 | `settle_mark_frame` (Percolator/Kani/Part3d.lean); `settle_mark_conservation` (Percolator/Kani/Part3d.lean); `settle_mark_aggregates` (Percolator/Kani/Part3d.lean) | proven under a stated hypothesis | hypothesis: `pnl_pos_tot ≤ 2^127` (aggregate part only) |
| 137 | `proof_touch_account_preserves_inv` | kani.rs:7267 | `touch_account_frame` (Percolator/Kani/Part1d.lean, Percolator/Kani/Part3c.lean); `touch_account_conservation` (Percolator/Kani/Part3c.lean); `touch_account_aggregates` (Percolator/Kani/Part3c.lean) | proven under a stated hypothesis | hypothesis: `pnl_pos_tot ≤ 2^127` (aggregate part only) |
| 138 | `proof_touch_account_full_preserves_inv` | kani.rs:7327 | `touch_account_full_preserves` (Percolator/Kani/Part3R3b.lean); `set_pnl_pp` (Percolator/Kani/Part3R3b.lean); `fundingPayStep_tinv` (Percolator/Kani/Part3R3b.lean); `touch_account_tinv` (Percolator/Kani/Part3R3b.lean); `settle_mark_tinv` (Percolator/Kani/Part3R3b.lean); `restartWarmupIf_tinv` (Percolator/Kani/Part3R3b.lean); `maintenanceFeeCharge_tinv` (Percolator/Kani/Part3R3b.lean); `settle_maintenance_fee_tinv` (Percolator/Kani/Part3R3b.lean); `capital_to_insurance_consAt` (Percolator/Kani/Part3R3b.lean) | partly proven | proven: conservation, capital ⊆ c_tot and final margin; `inv_aggregates`/`inv_per_account` after the call open |
| 139 | `proof_settle_loss_only_preserves_inv` | kani.rs:7391 | `settle_loss_only_inv` (Percolator/Kani/Part3d.lean) | proven for every value |  |
| 140 | `proof_accrue_funding_preserves_inv` | kani.rs:7454 | `accrue_funding_preserves` (Percolator/Kani/Part3c.lean) | proven for every value |  |
| 141 | `proof_init_in_place_satisfies_inv` | kani.rs:7518 | `new_inv` (Percolator/Kani/Part3.lean, Percolator/Proofs/Accounts.lean); `new_freeListOK` (Percolator/Kani/Part3.lean) | proven under a stated hypothesis | hypothesis: `MAX_ACCOUNTS < u16::MAX` (free-list sentinel) |
| 142 | `proof_set_pnl_preserves_conservation` | kani.rs:7544 | `set_pnl_frame` (Percolator/Kani/Part3.lean, Percolator/Proofs/Keeper.lean); `set_pnl_conservation` (Percolator/Kani/Part3.lean) | proven for every value |  |
| 143 | `proof_set_capital_decrease_preserves_conservation` | kani.rs:7600 | `set_capital_decrease_conservation` (Percolator/Kani/Part3.lean) | proven for every value |  |
| 144 | `proof_set_capital_aggregate_correct` | kani.rs:7630 | `set_capital_c_tot_delta` (Percolator/Kani/Part3.lean) | proven under a stated hypothesis | hypothesis: the increase does not overflow `c_tot` |
| 145 | `proof_lifecycle_trade_then_touch_full_conservation` | kani.rs:7682 | — | open |  |
| 146 | `proof_lifecycle_trade_crash_settle_loss_conservation` | kani.rs:7754 | — | open |  |
| 147 | `proof_lifecycle_trade_warmup_withdraw_topup_conservation` | kani.rs:7813 | — | open |  |
