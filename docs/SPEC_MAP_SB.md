# Clause map of the written specification (`percolator/spec.md`)

Source: `percolator/spec.md` of the public crate `colada-engine` at commit 5a45cbd, the
specification of the state machine `percolator/src/colada.rs`. Every normative sentence of the
document (a unit, range, bound, rounding direction, error condition, identity, invariant or
ordering) is one row, numbered by section; purely descriptive sentences are listed as
`descriptive`. Rust lines are `colada.rs` lines. Every cited theorem exists in this tree
(checked by `grep` over `ColadaEngine/`) and is about the executable model in
`ColadaEngine/Percolator/` that the trace replay runs; `./scripts/check.sh` builds all of them.
Theorems added for this map are in `Percolator/Proofs/SpecMapSB.lean`,
`Percolator/Proofs/SpecMapSB2.lean`, `Percolator/Proofs/SpecMapSB3.lean` and `Percolator/Proofs/SpecMapSB2x*.lean`. Per-clause notes, open statements and axioms:
`docs/scope/sb.md` and `docs/scope/sb2.md`.

**159 clauses: 59 proven, 33 proven under a stated hypothesis, 19 with a weaker theorem only, 1 without a theorem, 27 descriptive, 20 marked `differs`.**

Status meanings:
- `proven`: a theorem states the clause for every value.
- `proven under a stated hypothesis: …`: as `proven`, with the extra hypothesis named.
- `weaker theorem only: …`: the cited theorem states less than the clause; what is missing is named.
- `no theorem`: nothing in the tree states the clause.
- `descriptive`: the sentence fixes vocabulary, units, a recommendation or a wrapper obligation.
- `differs: see lane result`: the code does something other than the sentence; the cited theorem
  is the exact statement that holds.

| Clause | Specification (quoted or closely paraphrased) | Rust | Lean theorem(s) (file under `ColadaEngine/`) | Status |
|---|---|---|---|---|
| Goals.1 | One account's insolvency MUST NOT directly reduce any other account's protected principal. | `settle_warmup_to_capital` 3490, `execute_trade` 2978, `deposit` 2684, `withdraw` 2747, `liquidate_at_oracle` 2242, `keeper_crank` visit 1773 | `settle_warmup_frame` (Percolator/Kani/Part1d.lean); `execute_trade_frame` (Percolator/Kani/Part1P3c.lean); `deposit_frame` (Percolator/Kani/Part1c.lean); `withdraw_frame` (Percolator/Kani/Part1c.lean); `liquidate_Fr2` (Percolator/Proofs/SpecMapSB2xG.lean); `crank_visit_Fr` (Percolator/Proofs/SpecMapSB2xG.lean) | weaker theorem only: per-operation frame theorems (every other account unchanged) for warmup/loss settlement, trade, deposit, withdrawal, liquidation and each crank visit; none for the crank's dust collection |
| Goals.2 | Profits from short-lived oracle distortion MUST NOT be withdrawable immediately; they are time-gated by warmup and capped by system backing. | `warmup_cap_for` 720, `withdraw` 2747 | `warmup_cap_prorata` (Percolator/Proofs/SpecMapSB.lean); `nothing_vests_at_start` (Percolator/Kani/Part1b.lean); `withdraw_unvested_refused` (Percolator/Kani/Part1P3d.lean); `haircut_y_le` (Percolator/Proofs/Trading.lean) | proven under a stated hypothesis: warmup period > 0 (`sanitize_params`) |
| Goals.3 | When undercollateralized, haircuts MUST apply to junior profit claims before any protected principal. | `effective_pos_pnl` 971, `haircut_ratio` 938 | `effective_pos_pnl_le` (Percolator/Proofs/Accounts.lean); `effective_pos_pnl_lt_when_underbacked` (Percolator/Kani/Part3.lean); `haircut_payout` (Percolator/Proofs/Keeper.lean) | proven |
| Goals.4 | The engine MUST NOT create withdrawable claims exceeding vault tokens, except a bounded rounding slack. | conservation across operations | `deposit_consAt` (Percolator/Proofs/Trading.lean); `withdraw_conserved` (Percolator/Proofs/Trading.lean); `execute_trade_slab` (Percolator/Proofs/TradeInvFill.lean); `sum_effective_pos_pnl_le_residual` (Percolator/Kani/Part3.lean) | proven under a stated hypothesis: the aggregates are exact on the input (`SlabInv` / `ConsAt`) |
| Goals.5 | Liveness: no 'all OI = 0' or admin recovery needed; a profitable LP position MUST NOT block accounting progress. | whole engine | `crank_conversion_progress` (Percolator/Proofs/SpecMapSB2xH.lean); `keeper_crank_progress` (Percolator/Kani/FinalFKc.lean) | weaker theorem only: matured profit always converts in full on a crank visit, whatever the open interest, and every successful crank advances its cursor; that the crank call itself succeeds is not stated (`keeper_crank_wedged`) |
| Goals.6 | No zombie poisoning: accounting progress (warmup conversion) MUST occur without the owner calling user ops. | `keeper_crank` 1787, `settle_warmup_to_capital` 3546 | `warmup_cap_after_period` (Percolator/Proofs/SpecMapSB.lean); `settle_warmup_to_capital_for_crank_inv` (Percolator/Proofs/Accounts.lean) | differs: see lane result |
| Units.1 | `u128` amounts are quote-token atomic units. | types | — | descriptive |
| Units.2 | `i128` signed amounts are realized PnL in the same unit. | types | — | descriptive |
| Units.3 | `price: u64` is quote per 1 base, scaled by 1e6. | types | — | descriptive |
| Units.4 | `pos: i128` is in base units. | types | — | descriptive |
| Units.5 | `notional = ∣pos∣ * price / 1e6`, computed in `u128` with saturation/checked bounds. | inline 2928, 2960, 3129 | `notionalAt_exact` (Percolator/Proofs/SpecMapSB.lean) | proven under a stated hypothesis: `|pos|·price < 2^128` and `pos ≠ i128::MIN` (above it the saturated value is used, as the clause allows) |
| Bounds.1 | `price > 0` and `price ≤ MAX_ORACLE_PRICE` MUST be enforced. | `execute_trade` 2999, `withdraw` 2758, `keeper_crank` 1703 | `execute_trade_oracle_bounds` (Percolator/Proofs/SpecMapSB2xC.lean); `withdraw_oracle_bounds` (Percolator/Proofs/SpecMapSB2xC.lean); `keeper_crank_oracle_bounds` (Percolator/Proofs/SpecMapSB2xC.lean); `liquidate_oracle_bounds` (Percolator/Proofs/SpecMapSB2xC.lean) | differs: see lane result |
| Bounds.2 | `∣pos∣ ≤ MAX_POSITION_ABS` MUST be enforced. | `execute_trade` 3160 | `tradeLegs_ok` (Percolator/Proofs/Trading.lean) | proven (every trade leg; trades are the only position writes besides closes) |
| Bounds.3 | Multiply/divide MUST NOT wrap; overflow returns an error or a documented conservative fail-safe (equity 0 for margin). | `account_equity_mtm_at_oracle` 2898, `accrue_funding` 2400 | `equity_mtm_overflow_is_zero` (Percolator/Proofs/SpecMapSB.lean); `overflow_not_above_margin` (Percolator/Proofs/SpecMapSB.lean); `accrue_err_overflow` (Percolator/Kani/Part1P3b.lean) | proven |
| Map.1 | Symbol-to-code table (§1.4). | fields | — | descriptive |
| State.1 | `C_i: u128` protected principal; `PNL_i: i128` realized PnL. | `Account` 120 | — | descriptive |
| State.2 | `R_i` MUST satisfy `0 ≤ R_i ≤ max(PNL_i, 0)`. | `set_reserved_pnl` 1407, `set_pnl` 894 | `set_reserved_pnl_bounded` (Percolator/Proofs/SpecMapSB.lean) | differs: see lane result |
| State.3 | Warmup fields `w_start_i`, `w_slope_i`; position/funding fields; fee fields. | `Account` | — | descriptive |
| State.4 | `FeeDebt_i = max(0, -fee_credits_i)`. | 2910 | `equity_mtm_debt_subtracted` (Percolator/Proofs/SpecMapSB.lean) | proven |
| State.5 | `FeeDebt_i` is a liability used for margin checks and liquidation eligibility. | 2910, 3268 | `equity_mtm_debt_subtracted` (Percolator/Proofs/SpecMapSB.lean); `maintenance_margin_uses_full_equity` (Percolator/Kani/Part1P2b.lean); `tradeMarginChecks_iff` (Percolator/Proofs/Trading.lean) | proven |
| State.6 | `FeeDebt_i` does not enter the haircut math (`Residual`, `PNL_pos_tot`). | `haircut_ratio` 938 | `haircut_ratio_closed_form` (Percolator/Kani/Part3.lean) | proven under a stated hypothesis: `vault ≤ u128::MAX` (h is a function of V, C_tot, I, PNL_pos_tot only) |
| State.7 | Global `V`, `I` (senior within `V`), `I_floor`, `current_slot`. | `RiskEngine` | — | descriptive |
| State.8 | `max_accounts` is sanitized to the compile-time `MAX_ACCOUNTS` ceiling. | `sanitize_params` 657 | `sanitize_params_policy` (Percolator/Proofs/Accounts.lean) | proven |
| State.9 | `max_funding_rate_bps_per_slot` is the maximum absolute per-slot rate accepted. | `validate_funding_rate` 693 | `validate_funding_rate_ok_iff` (Percolator/Proofs/Accounts.lean) | proven |
| State.10 | `max_exec_deviation_bps` bounds matcher execution-price deviation from oracle. | `validate_exec_price_deviation` 701 | `validate_exec_price_deviation_ok_iff` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis: oracle and execution prices are `u64` |
| State.11 | `funding_rate_bps_per_slot_last` is the rate used for the interval starting at `last_funding_slot`; MUST be stored if rate depends on mutable state. | `accrue_funding` 2414 | `accrue_index_moves` (Percolator/Kani/Part1P3b.lean); `accrue_funding_small_lost` (Percolator/Proofs/Keeper.lean) | proven |
| State.12 | `C_tot = Σ C_i` over used accounts (MUST maintain). | `set_capital` 909 | `set_capital_aggregates` (Percolator/Proofs/Accounts.lean); `execute_trade_slab` (Percolator/Proofs/TradeInvFill.lean) | proven under a stated hypothesis: aggregates exact and non-saturating on the input |
| State.13 | `PNL_pos_tot = Σ max(PNL_i, 0)` (MUST maintain). | `set_pnl` 894 | `set_pnl_aggregates` (Percolator/Proofs/Accounts.lean); `execute_trade_slab` (Percolator/Proofs/TradeInvFill.lean) | proven under a stated hypothesis: aggregates exact and non-saturating on the input |
| State.14 | Optional `OI_tot = Σ ∣pos_i∣`. | `total_open_interest` | — | descriptive |
| Haircut.1 | `Residual = max(0, V − C_tot − I)`. | `signed_residual` 959, `haircut_ratio` 938 | `haircut_ratio_closed_form` (Percolator/Kani/Part3.lean); `haircut_num_le_residual` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis: `vault ≤ u128::MAX` |
| Haircut.2 | `Residual` is the only backing for junior profit claims. | `settle_warmup_to_capital` 3530 | `haircut_y_le` (Percolator/Proofs/Trading.lean); `haircut_payout` (Percolator/Proofs/Keeper.lean) | proven |
| Haircut.3 | Invariant `V ≥ C_tot + I` at all times. | every operation | `deposit_consAt` (Percolator/Proofs/Trading.lean); `withdraw_conserved` (Percolator/Proofs/Trading.lean); `execute_trade_slab` (Percolator/Proofs/TradeInvFill.lean); `close_account_conservation` (Percolator/Kani/Part2.lean); `mark_loss_conserved` (Percolator/Kani/FinalFOe.lean) | proven under a stated hypothesis: holds and aggregates exact on the input (inductive step per operation) |
| Haircut.4 | If `V < C_tot + I` the engine is corrupt and MUST halt/fail. | `signed_residual` 959 | — | differs: see lane result |
| Haircut.5 | If `PNL_pos_tot == 0`, `h = 1`. | `haircut_ratio` 940 | `haircut_one_of_no_profit` (Percolator/Proofs/SpecMapSB2xC.lean); `effective_full_of_no_profit` (Percolator/Proofs/SpecMapSB2xC.lean) | proven |
| Haircut.6 | Else `h_num = min(Residual, PNL_pos_tot)`, `h_den = PNL_pos_tot`, `h ∈ [0, 1]`. | `haircut_ratio` 938 | `haircut_ratio_closed_form` (Percolator/Kani/Part3.lean); `haircut_ratio_le_one` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis: `vault ≤ u128::MAX` |
| Equity.1 | `PNL_eff_pos_i = floor(PNL_pos_i · h_num / h_den)` (or `PNL_pos_i` if `PNL_pos_tot == 0`). | `effective_pos_pnl` 971 | `effective_pos_pnl_eq_share` (Percolator/Kani/Part3.lean); `effective_pos_pnl_le` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis: `PNL_pos_i · h_num < 2^128` (no saturation) |
| Equity.2 | `Eq_real_i = max(0, C_i + min(PNL_i, 0) + PNL_eff_pos_i)`. | 2892 (mark = 0) | `equity_mtm_exact` (Percolator/Kani/Part1P2b.lean) | proven under a stated hypothesis: the positive buckets sum below `u128::MAX` (mark = 0 case) |
| Equity.3 | `Eq_mtm_i = max(0, Eq_real_i + mark_i)` (clamp of `Eq_real` first). | `account_equity_mtm_at_oracle` 2892 | `equity_mtm_exact` (Percolator/Kani/Part1P2b.lean) | differs: see lane result |
| Equity.4 | `Eq_mtm_net_i = max(0, Eq_mtm_i − FeeDebt_i)`. | 2909–2915 | `equity_mtm_debt_subtracted` (Percolator/Proofs/SpecMapSB.lean); `equity_mtm_exact` (Percolator/Kani/Part1P2b.lean) | proven |
| Equity.5 | All margin checks MUST use `Eq_mtm_net_i`. | 2924, 2797, 3228–3275 | `maintenance_margin_uses_full_equity` (Percolator/Kani/Part1P2b.lean); `tradeMarginChecks_iff` (Percolator/Proofs/Trading.lean); `withdraw_keeps_margin` (Percolator/Kani/Part1f.lean) | proven |
| Equity.6 | After variation-margin settlement to the oracle, `mark_i = 0`. | `settle_mark_to_oracle` 2539 | `settle_mark_leaves_zero_mark` (Percolator/Proofs/SpecMapSB2xC.lean); `mark_at_entry` (Percolator/Proofs/SpecMapSB2xC.lean) | proven |
| Equity.7 | Positive `fee_credits_i` MUST NOT increase margin equity. | 2910 | `equity_mtm_credits_ignored` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Equity.8 | Negative `fee_credits_i` MUST reduce margin equity. | 2910–2915 | `equity_mtm_debt_subtracted` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Round.1 | `Σ PNL_eff_pos_i ≤ h_num ≤ Residual`. | `effective_pos_pnl` 971 | `sum_effective_pos_pnl_le_residual` (Percolator/Kani/Part3.lean) | proven under a stated hypothesis: aggregates exact, `vault ≤ u128::MAX` |
| Round.2 | Therefore junior profits cannot be over-withdrawable. | 3530 | `haircut_payout` (Percolator/Proofs/Keeper.lean); `haircut_y_le` (Percolator/Proofs/Trading.lean) | proven |
| Round.3 | `Residual − Σ PNL_eff_pos_i < K` (K = accounts with positive PnL). | 3600–3685 | `rounding_slack_bound` (Percolator/Kani/FinalFE107.lean); `residual_lt_sum_effective_add_count` (Percolator/Kani/Part3.lean) | proven under a stated hypothesis: `Residual ≤ PNL_pos_tot` |
| Round.4 | MAY set `MAX_ROUNDING_SLACK ≥ MAX_ACCOUNTS` and assert the slack bound. | 38, 3685 | — | descriptive |
| Agg.1 | `set_capital`: `C_tot += new_C − old_C`. | `set_capital` 909 | `set_capital_aggregates` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis: aggregates exact and non-saturating |
| Agg.2 | `set_pnl`: `PNL_pos_tot += max(new,0) − max(old,0)`; `PNL_i = new`. | `set_pnl` 894 | `set_pnl_aggregates` (Percolator/Proofs/Accounts.lean) | proven under a stated hypothesis: aggregates exact and non-saturating |
| Agg.3 | All PnL-modifying paths MUST call `set_pnl`. | every PnL write | `execute_trade_slab` (Percolator/Proofs/TradeInvFill.lean); `set_pnl_aggregates` (Percolator/Proofs/Accounts.lean) | weaker theorem only: the aggregates stay exact through `set_pnl` and through the trade's batch write; no theorem per remaining path |
| Agg.4 | Batch exception: deltas computed before assignment, aggregates updated after. | `execute_trade` 3352–3393 | `execute_trade_slab` (Percolator/Proofs/TradeInvFill.lean) | proven under a stated hypothesis: `SlabInv` on the input |
| Agg.5 | The batch exception is documented with a comment. | 3352 | — | descriptive |
| Warmup.1 | `T = warmup_period_slots`; `T == 0` MUST be rejected or sanitized to a positive period. | `sanitize_params` 666 | `sanitize_params_policy` (Percolator/Proofs/Accounts.lean) | proven |
| Warmup.2 | `AvailGross_i = max(PNL_i, 0) − R_i`. | 3517, 2363 | `i5_warmup_bounded_by_pnl` (Percolator/Kani/Part1b.lean); `warmup_slope_floor` (Percolator/Kani/Part1b.lean) | proven |
| Warmup.3 | `elapsed = s − w_start` (saturating); `cap = w_slope · elapsed`; `WarmableGross = min(AvailGross, cap)`. | `warmup_cap_for` 720 | `warmup_cap_before_period` (Percolator/Proofs/SpecMapSB.lean); `warmup_cap_after_period` (Percolator/Proofs/SpecMapSB.lean); `warmup_cap_for_le` (Percolator/Proofs/Accounts.lean) | differs: see lane result |
| Warmup.4 | Slope rule: `AvailGross == 0 → 0`, else `floor(AvailGross / T)`; `w_start = current_slot`. | `update_warmup_slope` 2354 | `warmup_slope_floor` (Percolator/Kani/Part1b.lean) | proven under a stated hypothesis: `T > 0` (`sanitize_params`), PnL an `i128` |
| Warmup.5 | The slope update runs after any change that increases `AvailGross` and after any conversion. | 2624, 3415–3452, 3547–3561 | `warmup_slope_floor` (Percolator/Kani/Part1b.lean); `touch_account_full_steps` (Percolator/Proofs/SpecMapSB2xC.lean); `tradeAfter_steps` (Percolator/Proofs/SpecMapSB2xD.lean); `conversion_restarts_clock` (Percolator/Proofs/SpecMapSB2xF.lean) | differs: see lane result |
| Warmup.6 | If `AvailGross < T` the slope MAY be 0; the profit then stays non-convertible until the full warmup period elapses. | 3546, 3555, 720 | `warmup_cap_after_period` (Percolator/Proofs/SpecMapSB.lean); `warmup_cap_prorata` (Percolator/Proofs/SpecMapSB.lean) | differs: see lane result |
| Warmup.7 | Mark profit: the slope MUST be updated before profit conversion. | `touch_account_full` 2622–2640 | `touch_account_full_steps` (Percolator/Proofs/SpecMapSB2xC.lean) | proven |
| Loss.1 | `need = −PNL_i`, `pay = min(need, C_i)`, `C_i −= pay`, `PNL_i += pay`. | `settle_loss_only` 3458, 3497 | `neg_pnl_settles_immediately` (Percolator/Kani/Part1d.lean) | proven under a stated hypothesis: PnL an `i128` |
| Loss.2 | Unpayable remainder MUST be written off (`set_pnl(i, 0)`). | 3476 | `neg_pnl_settles_immediately` (Percolator/Kani/Part1d.lean) | proven under a stated hypothesis: PnL an `i128` |
| Loss.3 | The write-off is represented globally by `Residual < PNL_pos_tot`. | — | — | descriptive |
| Loss.4 | Loss settlement MUST NOT charge any other account's `C_j`. | 3458 | `settle_warmup_frame` (Percolator/Kani/Part1d.lean) | proven |
| Conv.1 | Conversion MUST be invoked during withdrawals. | `withdraw` 2774 | `withdraw_frame` (Percolator/Kani/Part1c.lean) | proven (withdraw succeeds only through `touch_account_full`) |
| Conv.2 | `x = WarmableGross_i` at `current_slot`; if `x == 0`, do nothing. | 3526, 3546 | — | differs: see lane result |
| Conv.3 | `y` from the pre-conversion haircut: `y = x` if `PNL_pos_tot == 0`, else `floor(x · h_num / h_den)`. | 3529–3535 | `conversion_exact` (Percolator/Proofs/SpecMapSB3.lean); `haircut_y_le` (Percolator/Proofs/Trading.lean) | proven under a stated hypothesis: no fee debt (the sweep, Sweep.2, follows otherwise), PnL an `i128`, new capital below `2^128` |
| Conv.4 | `set_pnl(i, PNL_i − x)`; `C_i += y`. | 3538–3541 | `conversion_exact` (Percolator/Proofs/SpecMapSB3.lean) | proven under a stated hypothesis: as Conv.3 |
| Conv.5 | `w_start_i = current_slot`, then slope update per §5.4. | 3546–3561 | `conversion_restarts_clock` (Percolator/Proofs/SpecMapSB2xF.lean) | proven under a stated hypothesis: slot inside the slab |
| Conv.6 | Conversions are order-independent up to rounding; `h` changes only by bounded rounding. | — | — | no theorem |
| Sweep.1 | After any operation that increases `C_i` the engine MUST immediately attempt to pay fee debt. | 3542, 2740, 2643 | `pay_fee_debt_exact` (Percolator/Proofs/SpecMapSB2.lean) | weaker theorem only: the sweep's effect; that every principal increase is followed by it is the definitions' order |
| Sweep.2 | `pay = min(debt, C_i)`; `C_i −= pay`; `fee_credits_i += pay`; `I += pay`. | `pay_fee_debt_from_capital` 1319 | `pay_fee_debt_exact` (Percolator/Proofs/SpecMapSB2.lean) | differs: see lane result |
| Fund.1 | The engine MAY implement `F_global` and per-account `f_snap_i`. | — | — | descriptive |
| Fund.2 | `ΔF = Σ P_t · r_t / 10 000` over slots, quote per base scaled by 1e6. | `accrue_funding` 2430–2437 | `accrue_index_moves` (Percolator/Kani/Part1P3b.lean); `accrue_funding_small_lost` (Percolator/Proofs/Keeper.lean) | proven (truncated toward zero) |
| Fund.3 | Rates MUST be validated: `∣r_t∣ ≤ max_funding_rate_bps_per_slot`, with a panic-free absolute value over the full signed domain. | `validate_funding_rate` 693 | `validate_funding_rate_ok_iff` (Percolator/Proofs/Accounts.lean) | proven |
| Fund.4 | The wrapper MUST derive the rate from authenticated data; permissionless callers MUST NOT persist arbitrary rates. | wrapper | — | descriptive (wrapper obligation) |
| Fund.5 | Anti-retroactivity: state at slot `t1` MUST NOT affect funding charged for slots `< t1`. | `touch_account_full` 2604, `keeper_crank` 1730 | `accrue_index_moves` (Percolator/Kani/Part1P3b.lean); `touch_account_snapshot` (Percolator/Kani/Part1P2c.lean) | differs: see lane result |
| Fund.6 | An adversary MUST NOT delay a crank, change state, and have the new rate applied to the elapsed period. | `keeper_crank` 1730–1734 | `accrue_index_moves` (Percolator/Kani/Part1P3b.lean) | proven (the elapsed interval is charged at the stored rate) |
| Fund.7 | Funding SHOULD be piecewise-constant between rate-change events. | — | — | descriptive |
| Fund.8 | `accrue_funding_to(s)`: require `s ≥ last_funding_slot`; `dt`; `ΔF = price · rate_last · dt / 10 000`; `F += ΔF`; `last = s`. | `accrue_funding` 2400 | `accrue_index_moves` (Percolator/Kani/Part1P3b.lean); `accrue_funding_sets_last_slot` (Percolator/Proofs/Keeper.lean) | proven |
| Fund.9 | Rate-change rule: accrue with the stored rate, apply the operation, then store the next rate. | `keeper_crank` 1730–1734 | `keeper_crank_funding` (Percolator/Proofs/SpecMapSB2xB.lean); `f_crank_loop` (Percolator/Proofs/SpecMapSB2xA.lean) | proven |
| Fund.10 | A crank that recomputes the rate MUST do so after accrual, for the next interval only. | 1730–1734 | `keeper_crank_funding` (Percolator/Proofs/SpecMapSB2xB.lean); `keeper_crank_rate_next_interval_only` (Percolator/Proofs/SpecMapSB2xB.lean) | proven |
| Fund.11 | `dt ≤ MAX_FUNDING_DT` SHOULD hold, else sub-steps or an error. | 2421–2426 | `accrue_funding_wedge` (Percolator/Proofs/Keeper.lean) | proven (error when the stored rate is nonzero) |
| Fund.12 | On touch: `ΔF = F_global − f_snap_i`; payment `pos · ΔF / 1e6`; `set_pnl`; `f_snap_i = F_global`. | `settle_account_funding` 2486 | `touch_account_snapshot` (Percolator/Kani/Part1P2c.lean); `funding_payment_bounds` (Percolator/Proofs/Keeper.lean) | proven |
| Fund.13 | Funding rounding MUST not overpay from the vault. | 2500–2510 | `funding_payment_bounds` (Percolator/Proofs/Keeper.lean); `funding_pair_sum` (Percolator/Proofs/Keeper.lean); `funding_zero_sum` (Percolator/Proofs/Keeper.lean) | proven |
| Fund.14 | Mark settlement: `set_pnl(i, PNL_i + mark)`; `entry_i = oracle`. | `settle_mark_to_oracle` 2539 | `settle_mark_shape` (Percolator/Proofs/SettleInv.lean) | weaker theorem only: one PnL write then `entry = oracle`; the written value is not stated |
| Fee.1 | Trading fees MUST NOT be socialized; they are explicit transfers to insurance. | 3346–3348 | `tradeFill_at_oracle_zero_sum` (Percolator/Kani/Part3R2.lean); `execute_trade_insurance_up` (Percolator/Kani/Part1P3e.lean) | proven |
| Fee.2 | `fee = ceil(notional · trading_fee_bps / 10 000)` with ceiling division. | 3128–3137 | `tradeFee_is_ceiling` (Percolator/Proofs/SpecMapSB.lean) | proven under a stated hypothesis: `notional · bps < 2^128` (else `Overflow`) |
| Fee.3 | If `trading_fee_bps > 0` and `notional > 0`, then `fee ≥ 1`. | 3131 | `tradeFee_at_least_one` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Fee.4 | If `trading_fee_bps == 0`, then `fee = 0`. | 3131 | `tradeFee_zero_rate` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Fee.5 | Charging a fee: `C_payer −= fee`; `I += fee`. | 3193–3198, 3346–3350 | `tradeFill_at_oracle_zero_sum` (Percolator/Kani/Part3R2.lean); `execute_trade_fee_credits_exact` (Percolator/Kani/FinalFBd.lean) | differs: see lane result |
| Fee.6 | Maintenance fees are paid to insurance; fee credits SHOULD be spent first. | `settle_maintenance_fee` 1190 | `charge_maintenance_fee_money` (Percolator/Proofs/Accounts.lean) | weaker theorem only: capital paid equals the `c_tot` decrease and insurance gains at most that; credits-first is not stated |
| Fee.7 | An account that cannot pay accrues fee debt (`fee_credits < 0`). | 1190 | `fee_credits_never_inflate` (Percolator/Kani/Part1P2.lean) | weaker theorem only: fee credits never grow through a maintenance charge |
| Fee.8 | Fee debt MUST reduce margin equity via `Eq_mtm_net_i`. | 2910 | `equity_mtm_debt_subtracted` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Fee.9 | Fee debt MUST be swept from principal whenever principal becomes available. | 1319 | `pay_fee_debt_exact` (Percolator/Proofs/SpecMapSB2.lean) | proven under a stated hypothesis: `fee_credits > i128::MIN`, no insurance saturation |
| Fee.10 | Fee debt does not directly affect `h`. | 938 | `haircut_ratio_closed_form` (Percolator/Kani/Part3.lean) | proven under a stated hypothesis: `vault ≤ u128::MAX` |
| Margin.1 | `Notional_i = ∣pos_i∣ · P / 1e6`. | 2928 | `notionalAt_exact` (Percolator/Proofs/SpecMapSB.lean) | proven under a stated hypothesis: no `u128` saturation, `pos ≠ i128::MIN` |
| Margin.2 | `MM_req = Notional · maintenance_bps / 10 000`; healthy iff `Eq_mtm_net > MM_req`. | `is_above_margin_bps_mtm` 2924 | `maintenance_margin_uses_full_equity` (Percolator/Kani/Part1P2b.lean) | proven under a stated hypothesis: mark PnL computable, positive buckets below `u128::MAX` |
| Margin.3 | `IM_req = Notional · initial_bps / 10 000`. | 3292–3297 | `grow_requires_initial_margin` (Percolator/Proofs/SpecMapSB.lean); `flip_requires_initial_margin` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Margin.4 | Initial margin for risk-increasing ops: `Eq_mtm_net ≥ IM_req`. | `execute_trade` 3298, `withdraw` 2826 | `tradeMarginChecks_iff` (Percolator/Proofs/Trading.lean); `withdraw_keeps_margin` (Percolator/Kani/Part1f.lean) | differs: see lane result |
| Margin.5 | Risk-increasing when `∣new_pos∣ > ∣old_pos∣`. | 3285–3289 | `grow_requires_initial_margin` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Margin.6 | Risk-increasing when the position crosses zero (both non-zero). | 3287–3289 | `flip_requires_initial_margin` (Percolator/Proofs/SpecMapSB.lean); `risk_from_zero` (Percolator/Kani/FinalFOi.lean) | proven |
| Margin.7 | Risk-reducing trades only require maintenance margin. | 3290–3294 | `reduce_requires_maintenance_margin` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Margin.8 | Crossing zero detected as `(old > 0 ∧ new < 0) ∨ (old < 0 ∧ new > 0)`. | 3287 | — | descriptive |
| Liq.1 | Liquidatable when `pos ≠ 0` and, after a full settle to oracle, `Eq_mtm_net ≤ MM_req`. | `liquidate_at_oracle` 2242 | `maintenance_margin_uses_full_equity` (Percolator/Kani/Part1P2b.lean); `overflow_not_above_margin` (Percolator/Proofs/SpecMapSB.lean) | weaker theorem only: the predicate; no theorem that liquidation fires exactly at that boundary after a full settle |
| Liq.2 | Liquidation closes at oracle, realizing mark via `set_pnl`. | 2242 | `kani59_liquidation_conservation` (Percolator/Kani/Part2Q4.lean) | weaker theorem only: conservation through the close |
| Liq.3 | Then immediately loss settlement, conversion (recommended), fee-debt sweep. | 2138, 2219 | `close_core_no_loss` (Percolator/Proofs/SpecMapSB2xE.lean) | weaker theorem only: a full close ends with no negative PnL (loss paid from capital, the rest written off); that conversion and the fee-debt sweep run is the definition's call of `settle_warmup_to_capital` |
| Liq.4 | Liquidation fee from principal to insurance. | `charge_liquidation_fee_delta` 2160 | `kani61_fee_to_insurance` (Percolator/Kani/Part2Q4.lean) | proven under a stated hypothesis: conservation and exact `c_tot` on the input |
| Liq.5 | A position left after the fee MUST satisfy maintenance margin at the oracle; otherwise close it fully. | 2242–2326 | `liquidate_at_oracle_partial_above_mm` (Percolator/Kani/Part2Q5.lean); `liquidate_at_oracle_safe` (Percolator/Kani/Part2Q5.lean) | proven |
| Liq.6 | No global scans; the system stays live regardless of `OI_tot`. | — | — | descriptive |
| Touch.1 | Step 1: require `now_slot ≥ current_slot`, then set `current_slot = now_slot`. | `set_current_slot_monotonic` 711 | `set_current_slot_monotonic_spec` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Touch.2 | Step 2: accrue the global funding index to `current_slot`, then settle funding. | 2604–2609 | `touch_account_snapshot` (Percolator/Kani/Part1P2c.lean) | differs: see lane result |
| Touch.3 | Step 3: settle mark to oracle, `entry = oracle`. | 2622 | `settle_mark_shape` (Percolator/Proofs/SettleInv.lean) | weaker theorem only: see Fund.14 |
| Touch.4 | Step 4: charge maintenance fees. | 2637 | `touch_account_full_steps` (Percolator/Proofs/SpecMapSB2xC.lean) | proven |
| Touch.5 | Step 5: settle losses. | 2640 | `neg_pnl_settles_immediately` (Percolator/Kani/Part1d.lean) | proven |
| Touch.6 | Step 6: convert warmable profits. | 2640 | — | differs: see lane result |
| Touch.7 | Step 7: sweep fee debt from new principal. | 2643 | `pay_fee_debt_exact` (Percolator/Proofs/SpecMapSB2.lean) | proven under a stated hypothesis: `fee_credits > i128::MIN` |
| Touch.8 | `max_crank_staleness_slots < warmup_period_slots` (sanitize to `T − 1`). | `sanitize_params` 675 | `sanitize_params_policy` (Percolator/Proofs/Accounts.lean) | proven |
| Deposit.1 | `V += amount`. | 2730 | `deposit_consAt` (Percolator/Proofs/Trading.lean) | weaker theorem only: conservation after the deposit |
| Deposit.2 | `C_i += amount`, then the fee-debt sweep (and SHOULD `touch_account_full`). | 2711–2741 | `depositFeeCore_spec` (Percolator/Proofs/Trading.lean) | differs: see lane result |
| Withdraw.1 | `touch_account_full` MUST be called. | 2774 | `withdraw_frame` (Percolator/Kani/Part1c.lean) | proven |
| Withdraw.2 | Ensure `amount ≤ C_i`. | 2789 | `withdraw_frame` (Percolator/Kani/Part1c.lean) | proven |
| Withdraw.3 | Post-withdraw `Eq_mtm_net` MUST meet initial margin if `pos ≠ 0`. | 2818–2830 | `withdraw_keeps_margin` (Percolator/Kani/Part1f.lean); `withdraw_rejects_below_initial_margin` (Percolator/Kani/Part2.lean) | proven |
| Withdraw.4 | Effects: `C_i −= amount`; `V −= amount`. | 2833–2834 | `withdraw_frame` (Percolator/Kani/Part1c.lean) | proven |
| Trade.1 | Risk-increasing trades SHOULD be freshness-gated. | 3022–3031 | `execute_trade_fresh` (Percolator/Proofs/SpecMapSB2xD.lean) | proven (every trade needs a fresh crank; one growing either side's absolute position also a recent full sweep) |
| Trade.2 | `oracle_price`, `exec_price`, `size` MUST satisfy §1.3. | 2999–3074 | `execute_trade_oracle_le` (Percolator/Proofs/TradeCanon12.lean); `tradeLegs_ok` (Percolator/Proofs/Trading.lean) | weaker theorem only: oracle upper bound and resulting position bound |
| Trade.3 | `∣exec − oracle∣ · 10 000 / oracle ≤ max_exec_deviation_bps`. | `validate_exec_price_deviation` 701 | `validate_exec_price_deviation_ok_iff` (Percolator/Proofs/Accounts.lean); `deviation_refused` (Percolator/Kani/FinalFF4.lean) | proven |
| Trade.4 | The wrapper MUST enforce the user's limit price / slippage. | wrapper | — | descriptive (wrapper obligation) |
| Trade.5 | Steps 1–2: `touch_account_full` for both parties. | 3079–3126 | — | differs: see lane result |
| Trade.6 | Steps 3–4: apply position deltas (bounded); trade PnL zero-sum before fees via `set_pnl`. | 3148–3191 | `tradeLegs_ok` (Percolator/Proofs/Trading.lean) | proven |
| Trade.7 | Step 5: trading fees to insurance. | 3346–3348 | `tradeFill_at_oracle_zero_sum` (Percolator/Kani/Part3R2.lean) | proven |
| Trade.8 | Step 6: warmup slopes for accounts whose positive PnL increased. | 3415–3432 | `tradeAfter_steps` (Percolator/Proofs/SpecMapSB2xD.lean) | proven |
| Trade.9 | Step 7: store the next funding rate if the trade affects rate inputs. | — | — | descriptive (the engine's rate is an input of `keeper_crank`, §2.2) |
| Trade.10 | Step 8: always `Eq_mtm_net > MM_req`; if risk-increasing `Eq_mtm_net ≥ IM_req`. | 3276–3345 | `tradeMarginChecks_iff` (Percolator/Proofs/Trading.lean) | differs: see lane result |
| Trade.11 | Step 9: fee-debt sweep if principal was created. | 3542 via 3445 | `pay_fee_debt_exact` (Percolator/Proofs/SpecMapSB2.lean) | weaker theorem only: the sweep's effect |
| Crank.1 | A crank MAY accrue funding, touch a window, liquidate, garbage-collect. | 1703 | — | descriptive |
| Crank.2 | `keeper_crank` MUST call `accrue_funding_to(now_slot)` with the stored rate. | 1730 | `accrue_index_moves` (Percolator/Kani/Part1P3b.lean) | weaker theorem only: `accrue_funding` charges the stored rate; the call inside the crank is the definition |
| Crank.3 | A recomputed rate MUST be stored only for the next interval. | 1734 | `keeper_crank_rate_next_interval_only` (Percolator/Proofs/SpecMapSB2xB.lean); `keeper_crank_funding` (Percolator/Proofs/SpecMapSB2xB.lean) | proven |
| Crank.4 | `keeper_crank` MUST invoke warmup conversion and the fee-debt sweep for each touched account. | 1787 | `settle_warmup_to_capital_for_crank_inv` (Percolator/Proofs/Accounts.lean) | weaker theorem only: the invariant survives the call |
| Crank.5 | This ensures `PNL_pos_tot` cannot be permanently dominated by abandoned accounts. | 1787, 3546 | — | differs: see lane result |
| Crank.6 | A budgeted crank MUST keep a cursor so repeated calls visit all active accounts. | 1765–1876 | `keeper_crank_progress` (Percolator/Kani/FinalFKc.lean) | proven |
| Crank.7 | Correctness MUST NOT depend on OI == 0 recovery or admin intervention. | — | — | descriptive |
| Wrap.1 | Token parity of deposits, fee payments, top-ups and withdrawals. | wrapper | — | descriptive (wrapper obligation) |
| Wrap.2 | Signer mapping; `set_owner` authorized by the current owner or the first owner. | `set_owner` 1385 | `set_owner_PAI` (Percolator/Proofs/Accounts.lean) | weaker theorem only: invariants survive `set_owner`; the authorization rule is not stated |
| Wrap.3 | Oracle authenticity. | wrapper | — | descriptive (wrapper obligation) |
| Wrap.4 | Funding rate from authenticated policy, bounded by the cap. | wrapper, 693 | `validate_funding_rate_ok_iff` (Percolator/Proofs/Accounts.lean) | proven (the engine-side bound) |
| Wrap.5 | Matcher boundary: untrusted matcher, write-locked engine account. | wrapper, 3046–3074 | — | descriptive (wrapper obligation) |
| Wrap.6 | `now_slot` is the real monotonic slot; engine zeroed before `init_in_place`, initialized once. | `init_in_place` 789 | `init_in_place_PAI` (Percolator/Proofs/Accounts.lean) | weaker theorem only: invariants after `init_in_place`; 'exactly once' is a wrapper obligation |
| Why.1 | §11 rationale (no recovery function; h and crank conversion). | — | — | descriptive |
| Test.1 | Required test: `V ≥ C_tot + I` and `Σ PNL_eff_pos ≤ max(0, V − C_tot − I)`. | tests | `sum_effective_pos_pnl_le_residual` (Percolator/Kani/Part3.lean); `withdraw_conserved` (Percolator/Proofs/Trading.lean) | proven under a stated hypothesis: see Haircut.3, Round.1 |
| Test.2 | Inflated PnL cannot be withdrawn before warmup maturity. | tests | `withdraw_unvested_refused` (Percolator/Kani/Part1P3d.lean); `warmup_cap_prorata` (Percolator/Proofs/SpecMapSB.lean) | proven |
| Test.3 | Winners' conversions are haircutted; their principal is unaffected. | tests | `effective_pos_pnl_lt_when_underbacked` (Percolator/Kani/Part3.lean); `settle_warmup_frame` (Percolator/Kani/Part1d.lean) | proven |
| Test.4 | Liveness with OI > 0. | tests | `crank_conversion_progress` (Percolator/Proofs/SpecMapSB2xH.lean); `keeper_crank_progress` (Percolator/Kani/FinalFKc.lean) | weaker theorem only: matured profit always converts in full on a crank visit, whatever the open interest, and every successful crank advances its cursor; that the crank call itself succeeds is not stated (`keeper_crank_wedged`) |
| Test.5 | Rounding bound across many positive accounts. | tests | `rounding_slack_bound` (Percolator/Kani/FinalFE107.lean) | proven under a stated hypothesis: see Round.3 |
| Test.6 | Zombie regression: crank conversion reduces `PNL_pos_tot` over time. | tests | — | differs: see lane result |
| Test.7 | Fee-debt sweep after conversion (no fee bypass). | tests | `pay_fee_debt_exact` (Percolator/Proofs/SpecMapSB2.lean) | proven under a stated hypothesis: `fee_credits > i128::MIN` |
| Test.8 | Funding anti-retroactivity of the rate. | tests | `accrue_index_moves` (Percolator/Kani/Part1P3b.lean) | proven (rate); see Fund.5 for positions |
| Test.9 | IM for risk-increasing trades (including flips), MM for risk-reducing. | tests | `flip_requires_initial_margin` (Percolator/Proofs/SpecMapSB.lean); `grow_requires_initial_margin` (Percolator/Proofs/SpecMapSB.lean); `reduce_requires_maintenance_margin` (Percolator/Proofs/SpecMapSB.lean); `tradeMarginChecks_iff` (Percolator/Proofs/Trading.lean) | proven (with the strict boundary of Margin.4) |
| Ref.1 | §13 reference pseudocode (non-normative). | — | — | descriptive |
| Compat.1 | §14 compatibility notes. | — | — | descriptive |
