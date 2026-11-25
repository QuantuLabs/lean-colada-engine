# Scope FA: final round, Kani harnesses 3 11 23 29 30 37 42 43 44 45 (part 1)

Rust: `percolator/tests/kani.rs` and `percolator/src/colada.rs` of the public crate at 5a45cbd.

| # | Harness | Rust function (file:line) | Lean specification | Theorems (file) | Status | Hypotheses beyond the harness's own |
|---|---|---|---|---|---|---|
| 11 | `pnl_withdrawal_requires_warmup` (kani.rs:936) | `withdraw` colada.rs:2747 | `withdraw`, `withdrawCommit` (Vault.lean) | `withdraw_unvested_insufficient` (Kani/FinalFA4.lean); with `nothing_vests_at_start` (Part1b), `withdraw_unvested_refused` (Part1P3d) | partly proven: nothing vests at slot 0; never succeeds; and the error is exactly `InsufficientBalance` once the guards and the full settlement pass; open: the full settlement's success for the harness's flat account | `ht` the full settlement succeeds; guards `hcs`, `ho`, `hfresh`, `hsweep`, `hused` (the harness's new engine at slot 0) |
| 23 | `fast_frame_deposit_only_mutates_one_account_vault_and_warmup` (kani.rs:1410) | `deposit` colada.rs:2684 | `deposit`, `depositFeeCore` (Vault.lean) | `deposit_insurance_unchanged`, `depositFeeCore_zero`, `keeps_settle_warmup`, `keeps_warmupConvert`, `keeps_settleLoss` (Kani/FinalFA2.lean); with `deposit_frame` (Part1c) | proven: frame and vault (`deposit_frame`); insurance unchanged under the harness's own `test_params` (`maintenance_fee_per_slot = 0`) | `hfee` fee 0 (the harness's `test_params`); `hc0` credits ≥ 0 (fresh account) |
| 42 | `proof_fee_credits_never_inflate_from_settle` (kani.rs:2215) | `settle_maintenance_fee` colada.rs:1190 | `settle_maintenance_fee`, `charge_maintenance_fee` (Fees.lean) | `fee_credits_never_inflate_flat`, `settle_flat_ok`, `due_lt` (Kani/FinalFA1.lean); reuses `fee_credits_never_inflate` (Part1P2) | proven under a stated hypothesis: `maintenance_fee_per_slot < 2^63` | `hfee` (the harness: fee 1); `hc0` credits ≥ 0 (the harness: 0) |
| 43 | `proof_settle_maintenance_deducts_correctly` (kani.rs:2246) | `settle_maintenance_fee` colada.rs:1190 | same | `settle_maintenance_deducts_flat`, `charge_keeps` (Kani/FinalFA1.lean); reuses `settle_maintenance_deducts_exactly` (Part1P2) | proven under a stated hypothesis: `maintenance_fee_per_slot < 2^63` | `hfee`; `hins` insurance + capital ≤ u128::MAX (conservation) |
| 44 | `proof_keeper_crank_advances_slot_monotonically` (kani.rs:2285) | `keeper_crank` colada.rs:1703 | `keeper_crank` (Crank.lean) | `keeper_crank_no_risk_error`, `accrue_zero_rate_ok`, `fd0` (Kani/FinalFA3.lean); with `keeper_crank_gc_budget`, `keeper_crank_advanced` (P3b), `keeper_crank_last_slot` (P3f), `keeper_crank_current_slot` (P3g) | partly proven: every Ok-path assertion (P3b/f/g) and, new, `is_ok()` minus panics: on the harness's situation the crank never returns an `Err(RiskError)`; open: no panic | valid oracle, clock not going back, no stored funding rate, new rate within the cap, funding index an `i128` |
| 45 | `proof_keeper_crank_best_effort_settle` (kani.rs:2338) | `keeper_crank` colada.rs:1703 | same | `keeper_crank_no_risk_error` (Kani/FinalFA3.lean); with `caller_settle_never_fails` (P3b) | partly proven: never an `Err(RiskError)`, for every caller state (fees above capital included); open: no panic | same |

Every assertion of 42 and 43 is stated: success (`unwrap()`/`is_ok()`, from `settle_flat_ok`: a used, flat slot never fails), the
returned amount (= `fee · dt`), `last_fee_slot == now` (`charge_keeps`), capital − due, insurance + due, credits 0 (43) and
credits never rise (42). The lane-P2 hypothesis `fee · elapsed < 2^127` is now derived from the parameter bound
`maintenance_fee_per_slot < 2^63` and the elapsed time being a `u64` (`u64_sat_sub_lt`, `due_lt`).

## Open

- 11: `touch_account_full M {e with current_slot := now} idx now o = .ok et` for a used, flat account whose funding
  snapshot equals the global index (the harness's fresh account). Each step (funding settlement with a zero index move,
  mark settlement of a flat position, warmup restart, fee settlement of a flat account, warmup conversion) succeeds on a
  used slot; the lemma chain (position stays 0, slot stays used) was not written in this round.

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

| `withdraw_unvested_insufficient` | propext |

No `bv_decide`, no `native_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- 42/43: the harnesses run with `maintenance_fee_per_slot = 1`. The statements need the per-slot fee below `2^63`
  (so that `fee · dt`, `dt` a `u64`, fits the signed cast of `colada.rs:1218`); the crate does not bound this parameter
  itself, so the bound is a stated hypothesis on the market's parameters.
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
