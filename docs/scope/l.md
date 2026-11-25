# Scope L: the differential check of the Percolator state machine

This lane proves no theorem. It checks that the executable model, on which the `wt/g`, `wt/h`
and `wt/i` theorems are stated, computes what the Rust computes. `tracecheck`
(`docs/TRACE_CHECK.md`) runs the model on the vectors and traces written by
`percolator-vectors` (Rust engine `colada-engine/percolator`, commit `5a45cbd`,
`MAX_ACCOUNTS = 64`). A step agrees when the outcome (`ok` value, `err` variant, panic) and the
complete engine state, every field of every slot, are equal. A theorem about an operation below
is about the Rust only to the extent of this agreement.

Run: `percolator-vectors --steps 200000 --no-vectors` (116 traces, 200,115 steps, mixes a–d, both `init`s) plus the 20,000-step set with every per-function vector file (86 files, 20,000 vectors each). Native `tracecheck` (wt/g + wt/i) and the interpreted wt/h run: 0 result mismatches, 0 state mismatches, 0 vector mismatches; `rolled_back_state_differed` compared on 18,349 failing wt/h steps, 0 mismatches.

## Operations and readers

| Rust function (file:line) | Lean specification (module.name) | traces: steps, agreeing | status |
|---|---|---|---|
| `new` (colada.rs:735) | `Accounts.RiskEngine.new` | 81, 81 | agrees on every step |
| `init_in_place` (colada.rs:789) | `Accounts.init_in_place` | 10,118, 10,118 | agrees on every step |
| `set_pnl` (colada.rs:894) | `Aggregates.set_pnl` | 2,919, 2,919 | agrees on every step |
| `set_capital` (colada.rs:909) | `Aggregates.set_capital` | 2,851, 2,851 | agrees on every step |
| `recompute_aggregates` (colada.rs:920) | `Aggregates.recompute_aggregates` | 2,911, 2,911 | agrees on every step |
| `add_user` (colada.rs:1060) | `Accounts.add_user` | 6,771, 6,771 | agrees on every step |
| `add_lp` (colada.rs:1116) | `Accounts.add_lp` | 4,218, 4,218 | agrees on every step |
| `settle_maintenance_fee` (colada.rs:1190) | `Fees.settle_maintenance_fee` | 4,427, 4,427 | agrees on every step |
| `set_owner` (colada.rs:1385) | `Fees.set_owner` | 3,763, 3,763 | agrees on every step |
| `set_reserved_pnl` (colada.rs:1407) | `Fees.set_reserved_pnl` | 3,400, 3,400 | agrees on every step |
| `deposit_fee_credits` (colada.rs:1426) | `Fees.deposit_fee_credits` | 3,861, 3,861 | agrees on every step |
| `add_fee_credits` (colada.rs:1455) | `Fees.add_fee_credits` | 2,807, 2,807 | agrees on every step |
| `set_risk_reduction_threshold` (colada.rs:1468) | `Fees.set_risk_reduction_threshold` | 2,960, 2,960 | agrees on every step |
| `close_account` (colada.rs:1489) | `Fees.close_account` | 4,409, 4,409 | agrees on every step |
| `garbage_collect_dust` (colada.rs:1568) | `Fees.garbage_collect_dust` | 3,500, 3,500 | agrees on every step |
| `keeper_crank` (colada.rs:1703) | `Crank.keeper_crank` | 23,779, 23,779 | agrees on every step |
| `liquidate_at_oracle` (colada.rs:2242) | `Liquidation.liquidate_at_oracle` | 5,433, 5,433 | agrees on every step |
| `update_warmup_slope` (colada.rs:2354) | `Warmup.update_warmup_slope; Utilities.Local.update_warmup_slope` | 6,798, 6,798 | agrees on every step |
| `accrue_funding` (colada.rs:2400) | `Funding.accrue_funding` | 2,825, 2,825 | agrees on every step |
| `set_funding_rate_for_next_interval` (colada.rs:2457) | `Funding.set_funding_rate_for_next_interval` | 2,870, 2,870 | agrees on every step |
| `accrue_funding_with_rate` (colada.rs:2467) | `Funding.accrue_funding_with_rate` | 6,106, 6,106 | agrees on every step |
| `touch_account` (colada.rs:2523) | `Funding.touch_account; Utilities.Local.touch_account` | 19,656, 19,656 | agrees on every step |
| `settle_mark_to_oracle` (colada.rs:2539) | `Liquidation.settle_mark_to_oracle; Utilities.Local.settle_mark_to_oracle` | 22,030, 22,030 | agrees on every step |
| `touch_account_full` (colada.rs:2604) | `Liquidation.touch_account_full; Trading.Local.touch_account_full` | 10,806, 10,806 | agrees on every step |
| `deposit` (colada.rs:2684) | `Vault.deposit` | 7,865, 7,865 | agrees on every step |
| `withdraw` (colada.rs:2747) | `Vault.withdraw` | 8,033, 8,033 | agrees on every step |
| `execute_trade` (colada.rs:2978) | `Trading.execute_trade` | 18,732, 18,732 | agrees on every step |
| `settle_loss_only` (colada.rs:3458) | `Trading.settle_loss_only` | 2,953, 2,953 | agrees on every step |
| `settle_warmup_to_capital` (colada.rs:3490) | `Trading.settle_warmup_to_capital` | 4,851, 4,851 | agrees on every step |
| `top_up_insurance_fund` (colada.rs:3573) | `Vault.top_up_insurance_fund` | 4,004, 4,004 | agrees on every step |
| `advance_slot` (colada.rs:3689) | `Utilities.advance_slot` | 2,940, 2,940 | agrees on every step |
| view `is_used` (colada.rs:836) | `Bitmap.is_used` | 1,559, 1,559 | agrees on every step |
| view `haircut_ratio` (colada.rs:938) | `Aggregates.haircut_ratio` | 1,562, 1,562 | agrees on every step |
| view `effective_pos_pnl` (colada.rs:971) | `Aggregates.effective_pos_pnl` | 1,491, 1,491 | agrees on every step |
| view `effective_equity` (colada.rs:987) | `Aggregates.effective_equity` | 1,489, 1,489 | agrees on every step |
| view `withdrawable_pnl` (colada.rs:2328) | `Warmup.withdrawable_pnl` | 1,459, 1,459 | agrees on every step |
| view `compute_liquidation_close_amount` (colada.rs:1946) | `Liquidation.compute_liquidation_close_amount` | 1,521, 1,521 | agrees on every step |
| view `account_equity` (colada.rs:2877) | `Trading.account_equity` | 1,505, 1,505 | agrees on every step |
| view `account_equity_mtm_at_oracle` (colada.rs:2892) | `Trading.account_equity_mtm_at_oracle` | 1,512, 1,512 | agrees on every step |
| view `is_above_margin_bps_mtm` (colada.rs:2924) | `Trading.is_above_margin_bps_mtm` | 1,554, 1,554 | agrees on every step |
| view `is_above_maintenance_margin_mtm` (colada.rs:2941) | `Trading.is_above_maintenance_margin_mtm` | 1,489, 1,489 | agrees on every step |
| view `require_fresh_crank` (colada.rs:1654) | `Crank.require_fresh_crank; Utilities.Local.require_fresh_crank` | 3,014, 3,014 | agrees on every step |
| view `require_recent_full_sweep` (colada.rs:1665) | `Crank.require_recent_full_sweep; Utilities.Local.require_recent_full_sweep` | 2,930, 2,930 | agrees on every step |
| view `risk_reduction_threshold` (colada.rs:1474) | `Fees.risk_reduction_threshold` | 1,504, 1,504 | agrees on every step |
| view `check_conservation` (colada.rs:3601) | `Utilities.check_conservation` | 1,466, 1,466 | agrees on every step |

The four operations whose model exists twice, `update_warmup_slope`, `touch_account`,
`settle_mark_to_oracle` and `touch_account_full`, are checked twice: the `wt/h` definition in
the interpreted run, and the `wt/i` copy in `Local` in the native run. Their step counts add up
the two runs.

No Kani harness is settled here. The traces show the model agrees with the Rust on the inputs
drawn. They prove nothing for all inputs.

## Per-function vectors

| file | model | vectors | status |
|---|---|---|---|
| `percolator.I128.*` (33 files, `i128.rs`) | `Percolator/I128.lean` (meaning) and `Percolator/I128Limbs.lean` `I128Bpf` (deployed halves) | 20,000 per file | both agree on every vector |
| `percolator.U128.*` (32 files) | `Percolator/I128.lean` `U128` and `I128Limbs.lean` `U128Bpf` | 20,000 per file | both agree on every vector |
| `percolator.RiskEngine.*` (17 files), `Account.*` (3), `AccountKind.as_u8` | the readers named in the table above; `new`, `init_in_place` (with one checked field non-zero), `mark_pnl_for_position` (`Utilities.Local`), `signed_residual` | 20,000 per file | agree on every vector |

## Open

- Not compared: `matcher_called` (`execute_trade`). The model does not say whether it called
  the matcher.
- `rolled_back_state_differed` is compared only for the `EngM` operations of `wt/h` and for
  `accrue_funding_with_rate`. The other models return no state on an error.
- Not exercised by these traces: the production build (`MAX_ACCOUNTS = 4096`) and the Kani
  build (`MAX_ACCOUNTS = 4`).
- `init_in_place` after step 0 almost always fails with `Unauthorized`, because the engine is no longer zero. Its `ok`
  path is exercised by step 0 of the `init_in_place` traces and by `percolator.RiskEngine.init_in_place`
  (10,084 `ok` vectors).
- The production build cannot be generated: `diff/src/percolator_trace.rs:481` calls
  `add_fee_credits`, which `--no-default-features` removes, so the documented production
  command does not compile.
- One environment: the replay runs in two parts (native `wt/g` + `wt/i`; interpreted `wt/h`)
  until the names listed below are disjoint.

## Axioms

The checker states no theorem. `tracecheck` and `RunH.lean` are programs. None of the
`DiffPercolator` files contains `sorry`, `axiom`, `native_decide`, `partial`, `unsafe`,
`opaque` or `implemented_by`. (Lean core's `repeat` loop, used to stream the files, is itself
`partial` inside core.)

## Differences found between the Rust and the earlier draft or the Kani statements

None from the replay: on every input drawn, the model agrees with the Rust.

The model as merged does not compile into one environment. These are model errors for the
owning branches:

- `ColadaEngine.Percolator.touch_account_for_force_realize` is defined in `Fees.lean:100` (`wt/g`)
  and in `Liquidation.lean:330` (`wt/h`). `touch_account_for_liquidation` is in `Fees.lean:116`
  (`wt/g`) and in `Liquidation.lean:337` (`wt/h`). As a result, `lake build` (and so
  `scripts/check.sh`) fails on the merged tree.
- `ColadaEngine.Percolator.Local` is defined both in `Warmup.lean` (`wt/h`) and in
  `Utilities.lean` (`wt/i`), with the same helpers: `is_used`, `set_pnl`, `set_capital`,
  `signed_residual`, `haircut_ratio`, `effective_pos_pnl`, `set_current_slot_monotonic`,
  `warmup_cap_for`, `pay_fee_debt_from_capital`. `settle_maintenance_fee` is defined both in
  `Liquidation.lean:89` (`wt/h`) and in `Trading.lean:80` (`wt/i`).
