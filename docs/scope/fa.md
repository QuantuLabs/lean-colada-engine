# Scope FA: final round, Kani harnesses 3 11 23 29 30 37 42 43 44 45 (part 1)

Rust: `percolator/tests/kani.rs` and `percolator/src/colada.rs` of the public crate at 5a45cbd.

| # | Harness | Rust function (file:line) | Lean specification | Theorems (file) | Status | Hypotheses beyond the harness's own |
|---|---|---|---|---|---|---|
| 3 | `i5_warmup_determinism` (kani.rs:662) | `withdrawable_pnl` | — | — | open (not restated): the harness calls the same pure function twice on the same state; in Lean that is `rfl` and carries no information | — |
| 11 | `pnl_withdrawal_requires_warmup` (kani.rs:936) | `withdraw` colada.rs:2747; `touch_account_full` colada.rs:2604 | `withdraw`, `withdrawCommit` (Vault.lean), `touch_account_full` (Trading.lean) | `withdraw_unvested_insufficient_flat`, `touch_full_flat_ok` (Kani/FinalFA5.lean); `withdraw_unvested_insufficient` (Kani/FinalFA4.lean); with `nothing_vests_at_start` (Part1b) | proven: nothing vests at slot 0, and the withdrawal fails with exactly `InsufficientBalance` (one of Kani's two errors) | only the harness's setup: used flat account with capital 0, funding snapshot = global index (an `i128`), warmup clock at or after `now`, period > 0, amount > 0, valid oracle, clock not going back, fresh crank, recent sweep |
| 23 | `fast_frame_deposit_only_mutates_one_account_vault_and_warmup` (kani.rs:1410) | `deposit` colada.rs:2684 | `deposit`, `depositFeeCore` (Vault.lean) | `deposit_ok` (Kani/FinalFA6.lean); `deposit_insurance_unchanged`, `depositFeeCore_zero`, `keeps_settle_warmup`, `keeps_warmupConvert`, `keeps_settleLoss` (Kani/FinalFA2.lean); with `deposit_frame` (Part1c) | proven under a stated hypothesis: `maintenance_fee_per_slot = 0` (the harness's `test_params`) for "insurance unchanged"; success, frame and vault with only the harness's setup | `hfee` fee 0; `hc0` credits ≥ 0 (fresh account); for success: clock not going back, used slot, the deposit's own `u128` headroom check passes |
| 29 | `fast_valid_preserved_by_withdraw` (kani.rs:1684) | `withdraw` colada.rs:2747; `touch_account_full` colada.rs:2604 | `withdraw` (Vault.lean), `touch_account_full` (Trading.lean) | `withdraw_keeps_valid_flat`, `P_touch_full` and step lemmas (Kani/FinalFA7.lean); with `withdraw_frame` (Part1c), `settle_warmup_keeps_reserved`, `settle_warmup_structural` (Part1P2d) | partly proven: `valid_state` after a successful withdrawal, under a stated hypothesis: the withdrawing account holds no position; open: the harness's `is_ok()` (withdrawal success) | `hflat` no position (the harness's fresh user); `hr` the per-account clause before (the harness's `assume(valid_state)`) |
| 30 | `fast_valid_preserved_by_execute_trade` (kani.rs:1709) | `execute_trade` colada.rs:2978 | `execute_trade` (Trading.lean) | — | open (not attempted in this round) | — |
| 37 | `withdraw_calls_settle_enforces_pnl_or_zero_capital_post` (kani.rs:1979) | `withdraw` colada.rs:2747 | `withdraw` (Vault.lean) | unchanged: `withdraw_leaves_no_loss`, `touch_full_pnl_nonneg` (Part1f) | partly proven (unchanged): Ok path; the state after an `Err` is not modelled (a failing transaction is rolled back, the model returns the error only) | — |
| 42 | `proof_fee_credits_never_inflate_from_settle` (kani.rs:2215) | `settle_maintenance_fee` colada.rs:1190 | `settle_maintenance_fee`, `charge_maintenance_fee` (Fees.lean) | `fee_credits_never_inflate_flat`, `settle_flat_ok`, `due_lt` (Kani/FinalFA1.lean); reuses `fee_credits_never_inflate` (Part1P2) | proven under a stated hypothesis: `maintenance_fee_per_slot < 2^63` | `hfee` (the harness: fee 1); `hc0` credits ≥ 0 (the harness: 0) |
| 43 | `proof_settle_maintenance_deducts_correctly` (kani.rs:2246) | `settle_maintenance_fee` colada.rs:1190 | same | `settle_maintenance_deducts_flat`, `charge_keeps` (Kani/FinalFA1.lean); reuses `settle_maintenance_deducts_exactly` (Part1P2) | proven under a stated hypothesis: `maintenance_fee_per_slot < 2^63` | `hfee`; `hins` insurance + capital ≤ u128::MAX (conservation) |
| 44 | `proof_keeper_crank_advances_slot_monotonically` (kani.rs:2285) | `keeper_crank` colada.rs:1703 | `keeper_crank` (Crank.lean) | `keeper_crank_no_risk_error`, `accrue_zero_rate_ok`, `fd0` (Kani/FinalFA3.lean); with `keeper_crank_gc_budget`, `keeper_crank_advanced` (P3b), `keeper_crank_last_slot` (P3f), `keeper_crank_current_slot` (P3g) | partly proven: every Ok-path assertion (P3b/f/g) and, new, `is_ok()` minus panics: on the harness's situation the crank never returns an `Err(RiskError)`; open: no panic | valid oracle, clock not going back, no stored funding rate, new rate within the cap, funding index an `i128` |
| 45 | `proof_keeper_crank_best_effort_settle` (kani.rs:2338) | `keeper_crank` colada.rs:1703 | same | `keeper_crank_no_risk_error` (Kani/FinalFA3.lean); with `caller_settle_never_fails` (P3b) | partly proven: never an `Err(RiskError)`, for every caller state (fees above capital included); open: no panic | same |

Every assertion of 42 and 43 is stated: success (`unwrap()`/`is_ok()`, from `settle_flat_ok`: a used, flat slot never fails), the
returned amount (= `fee · dt`), `last_fee_slot == now` (`charge_keeps`), capital − due, insurance + due, credits 0 (43) and
credits never rise (42). The lane-P2 hypothesis `fee · elapsed < 2^127` is now derived from the parameter bound
`maintenance_fee_per_slot < 2^63` and the elapsed time being a `u64` (`u64_sat_sub_lt`, `due_lt`).

## Open

- 29: the harness's `is_ok()`: a flat account that deposited `d` withdraws `w ≤ d` successfully. Needs the capital after
  the full settlement equal to the deposit (no loss, no fee with `test_params`) and the guards on the fresh engine.
- 30: not attempted (`valid_state` through `execute_trade`: both legs' settlement plus the position update).
- 44, 45: the no-panic half of `is_ok()`. Statement tried: for the harnesses' engines,
  `(keeper_crank …).exec e ≠ (.error .panic, _)`. It needs, under `RiskEngine.WF`: every `usedWord`/`accountAt` index
  inside the bitmap and the slab (`ACCOUNT_IDX_MASK M` with `M` a power of two, `used.size = ⌈M/64⌉`), the loop counters
  below their widths (`chkU 16/32` in `crank_visit`, `Crank.lean:141–174`), and the liquidation fee rounding
  (`u128_add_strict … 9999`, `Liquidation.lean:154`) not overflowing. Not reached in this round.

## Axioms

| Theorem | `#print axioms` |
|---|---|
| `u64_sat_sub_lt`, `due_lt`, `settle_flat_ok` | propext, Quot.sound |
| `charge_keeps` | propext |
| `deposit_insurance_unchanged`, `depositFeeCore_zero`, `keeps_settle_warmup`, `keeps_warmupConvert` | propext, Quot.sound |
| `fee_credits_never_inflate_flat`, `settle_maintenance_deducts_flat` | propext, Classical.choice, Quot.sound |
| `keeper_crank_no_risk_error` | propext, Classical.choice, Quot.sound |
| `accrue_zero_rate_ok`, `fd0` | propext, Quot.sound |
| `deposit_ok` | propext, Quot.sound |
| `withdraw_keeps_valid_flat`, `P_touch_full` | propext, Classical.choice, Quot.sound |
| `withdraw_unvested_insufficient`, `touch_full_flat_ok`, `withdraw_unvested_insufficient_flat` | propext, Quot.sound |

No `bv_decide`, no `native_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- 42/43: the harnesses run with `maintenance_fee_per_slot = 1`. The statements need the per-slot fee below `2^63`
  (so that `fee · dt`, `dt` a `u64`, fits the signed cast of `colada.rs:1218`); the bound is a stated hypothesis on the
  market's parameters.
- 42: with pre-existing fee debt (credits < 0) the settlement repays debt from capital and the credits move toward 0; the
  general form is `fee_credits_never_inflate` (credits' ≤ max(credits, 0)); the harness's literal form needs credits ≥ 0.
- 23: Kani's "insurance unchanged" is stated with the two conditions it relies on: the harness's `test_params` (no
  maintenance fee) and an account without fee debt. With a fee, the deposit pays accrued debt into insurance first
  (`colada.rs:2696–2725`), by design. The insurance bound needed for `+ 0` to be exact comes from the deposit's own
  inflow check (`check_inflow`), not from an extra hypothesis.
- 44/45: Kani's `is_ok()` covers both `Err` values and panics; the Lean statement splits them. The `RiskError` half is
  proven for every caller state and every account population with only the harnesses' own setup as hypotheses (lane
  Q2's `keeper_crank_best_effort` names the possible errors but not for a given state; `keeper_crank_no_risk_error`
  pins them to the state the crank starts from).
- 29: the statement carries the harness's flat-account hypothesis; `valid_state` through the withdrawal of an account
  with a position is not stated here.
