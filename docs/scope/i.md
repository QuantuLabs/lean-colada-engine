# Scope I — `percolator/src/colada.rs` lines 2676–3692

Deposits and withdrawals, trading (`execute_trade` and its checks, fees, margin, positions, PnL,
the `MatchingEngine` / `TradeExecution` boundary), and the utilities to the end of the file.

Lean files: `ColadaEngine/Percolator/Vault.lean`, `Trading.lean`, `Utilities.lean`,
`Proofs/Trading.lean`.

## Coverage

Generated with `awk 'NR>=2676 && NR<=3692' colada.rs | grep -nE "fn |const |struct |enum |trait "`
(13 items; the closure `eff_pos_pnl_inline` at 3212 is listed too).

| Rust function (file:line) | Lean spec | Theorems | Status | Kani harness settled |
|---|---|---|---|---|
| `deposit` colada.rs:2684 | `deposit`, `depositFeeCore` (Vault.lean) | `deposit_vault`, `deposit_consAt`, `deposit_samePos`, `oi_exact_preserved` | modelled, proven | `fast_i2_deposit_preserves_conservation` (for every state with `Conserved` and the account's capital/PnL inside the aggregates); frame part of `fast_frame_deposit_only_mutates_one_account_vault_and_warmup` for positions and OI |
| `withdraw` colada.rs:2747 | `withdraw`, `withdrawCommit`, `withdrawEquityAfter` | `withdrawCommit_ok`, `withdraw_spec`, `withdraw_conserved`, `withdraw_samePos`, `oi_exact_preserved` | modelled, proven | `withdrawal_requires_sufficient_balance`, `withdrawal_rejects_if_below_initial_margin_at_oracle`, `withdrawal_maintains_margin_above_maintenance` (all inputs); conservation part of `fast_i2_withdraw_preserves_conservation` |
| `account_equity` colada.rs:2877 | `account_equity` | spot checks | modelled | — |
| `account_equity_mtm_at_oracle` colada.rs:2892 | `account_equity_mtm_at_oracle`, `payDebt3` | spot checks | modelled | — |
| `is_above_margin_bps_mtm` colada.rs:2924 | `is_above_margin_bps_mtm`, `notionalAt` | spot checks | modelled | — |
| `is_above_maintenance_margin_mtm` colada.rs:2941 | `is_above_maintenance_margin_mtm` | used in `withdraw_spec` | modelled | — |
| `liq_priority_score` colada.rs:2953 | `liq_priority_score` | spot checks | modelled | — |
| `execute_trade` colada.rs:2978 | `execute_trade` = `tradeChecks` → matcher → `validateExecution` → `tradeFill` (`tradeSettle`, `tradeFee`, `tradeLegs`, `tradeMarginChecks`, `tradeCommit`, `tradeAfter`) | `execute_trade_rejects_invalid_execution`, `execute_trade_positions`, `execute_trade_oi`, `execute_trade_vault`, `tradeFill_fee`, `tradeMarginChecks_iff`, `tradeLegs_ok`, `tradeChecks_ok`, `validateExecution_ok` | modelled, proven (conservation open) | `fast_frame_execute_trade_only_mutates_two_accounts` (positions), `proof_execute_trade_margin_enforcement`, `proof_trade_pnl_zero_sum` (any execution price, stage level), `proof_trade_creates_funding_settled_positions` not settled |
| closure `eff_pos_pnl_inline` colada.rs:3212 | `effPosInline`, `projectedHaircut`, `tradeSideEquity` | inside `tradeMarginChecks_iff` | modelled | — |
| `settle_loss_only` colada.rs:3458 | `settle_loss_only`, `settleLossCore`, `lossPayStep` | `settle_loss_only_conserved`, `settle_loss_only_samePos`, `settle_loss_only_vault` | modelled, proven | `proof_settle_loss_only_preserves_inv` (conservation part) |
| `settle_warmup_to_capital` colada.rs:3490 | `settle_warmup_to_capital`, `warmupConvertCore` | `settle_warmup_to_capital_conserved`, `settle_warmup_to_capital_vault`, `settle_warmup_to_capital_samePos` | modelled, proven | conservation part of `proof_settle_warmup_preserves_inv` |
| `top_up_insurance_fund` colada.rs:3573 | `top_up_insurance_fund` | `top_up_spec`, `top_up_wf`, `top_up_samePos` | modelled, proven | `fast_valid_preserved_by_top_up_insurance_fund` (field ranges), `proof_top_up_insurance_preserves_inv` (conservation part) |
| `check_conservation` colada.rs:3601 | `check_conservation`, `ConservationAcc`, `conservationStep` | spot checks | modelled | — |
| `advance_slot` colada.rs:3689 | `advance_slot` | `advance_slot_wf`, `advance_slot_samePos` | modelled, proven | — |

Local copies (namespace `ColadaEngine.Percolator.Local`, each with its Rust line in the docstring):
`validate_exec_price_deviation` 701, `set_current_slot_monotonic` 711, `warmup_cap_for` 720,
`is_used` 836, `for_each_used` 872 (`usedIndices`), `set_pnl` 894, `set_capital` 909,
`haircut_ratio` 938, `signed_residual` 959, `effective_pos_pnl` 971, `check_inflow` 1030,
`settle_maintenance_fee` 1190 (`maintenanceFeeCharge`), `pay_fee_debt_from_capital` 1319,
`require_fresh_crank` 1654, `require_recent_full_sweep` 1665, `mark_pnl_for_position` 1910,
`update_warmup_slope` 2354, `settle_account_funding` 2479 (`fundingPayStep`), `touch_account`
2523, `settle_mark_to_oracle` 2539, `touch_account_full` 2604.

Test-only code, not modelled: the `#[cfg(any(test, kani))] debug_assert!` in `withdraw` (2857).

Structure notes: `execute_trade`, `tradeChecks`, `validateExecution` and `withdrawCommit` are
written as staged helpers / explicit `if … else` chains; the order of every check and every
error variant is the Rust order. A `do` block with early `if … then throw` is semantically the
same chain; the explicit form only keeps proofs small.

## Invariants and what preserves them

| Invariant | Preserved by (proven) |
|---|---|
| `OIExact M e` (`total_open_interest = Σ_{j<M} |position_j|`) with `PosBounded` | `deposit`, `withdraw`, `execute_trade`, `settle_loss_only`, `settle_warmup_to_capital`, `top_up_insurance_fund`, `advance_slot` (`oi_exact_preserved`) |
| `Conserved` (`c_tot + insurance ≤ vault`) | `deposit` (`deposit_consAt`), `withdraw` (`withdraw_conserved`), `top_up_insurance_fund` (`top_up_spec`), `settle_loss_only`, `settle_warmup_to_capital`; `advance_slot` touches none of its fields |
| `RiskEngine.WF` | `top_up_insurance_fund`, `advance_slot` |
| `vault` unchanged | `execute_trade` (`execute_trade_vault`), `touch_account_full`, `settle_loss_only`, `settle_warmup_to_capital` |

## Open

- `Conserved` through `execute_trade`: not proven. The single-account step lemmas (`CP`) do not
  compose across two accounts: after one side's settlement the other side needs
  `cap_u + cap_l ≤ c_tot` and `posPart pnl_u + posPart pnl_l ≤ pnl_pos_tot`, and the saturating
  `pnl_pos_tot` update does not keep the second without a bound on the aggregate. Statement tried:
  `Conserved e → execute_trade … = .ok e' → Conserved e'`.
- `RiskEngine.WF` through `deposit`, `withdraw`, `execute_trade`, `settle_*`: not proven (needs
  `Account.WF` range facts for every settlement step).
- "A deposit raises capital by exactly the amount": false as stated for the Rust. The deposit pays
  accrued maintenance-fee debt into insurance first, then settles losses and matured profit, then
  sweeps remaining fee debt. Proven instead: the vault rises by exactly the amount
  (`deposit_vault`) and the vault still covers capital plus insurance (`deposit_consAt`).
- Trade zero-sum of realised PnL is proven at the legs stage (`tradeLegs_ok`: user `+t`, LP `−t`);
  end-to-end PnL after `tradeAfter` (loss settlement, warmup conversion) is not stated.
- The capital equality in `withdraw_spec` is stated for a `u128` settled capital (`< 2^128`), the
  Rust field type; `Account.WF` preservation by `touch_account_full` is not proven.

## Axioms

Every theorem was checked with `#print axioms`. All 135 depend only on Lean's standard axioms:
38 on `propext`; 67 on `propext, Quot.sound`; 15 on `propext, Classical.choice, Quot.sound`;
15 on none. No `sorryAx`, no custom axiom.

## Differences found between the Rust and the earlier draft or the Kani statements

- `proof_trade_pnl_zero_sum` (Kani) fixes `exec_price = oracle`, so the trade PnL is 0 and only
  the fee is checked. `tradeLegs_ok` holds for every execution price: the user is booked
  `+t` and the LP `−t` with `t = (oracle − exec_price)·exec_size / 10^6` (truncated).
- Kani frame harnesses (`fast_frame_execute_trade_only_mutates_two_accounts`) run on concrete
  small engines; `execute_trade_positions` holds for every engine with `accounts.size = M` and
  every matcher, and adds that the fill never exceeds the request nor reverses its direction.
- The full-sweep freshness gate (3019–3031) counts a request as risk-increasing only when the
  absolute position grows; the margin check (3280–3291) also counts a zero crossing. The model
  keeps both definitions as written (`tradeChecks` vs `tradeRiskIncreasing`).
- `withdraw` refuses `new_equity_mtm < initial_margin_required` (2846) while the trade margin
  check refuses `equity ≤ required` (3298, 3346). The model keeps both.
- `exec_size == 0` returns `Ok(())` after `current_slot` was already advanced (2989); the model
  returns the engine with the advanced slot.

## Functions that mutate before a later check can fail

- `execute_trade`: `set_current_slot_monotonic` (2989) before every check; `touch_account`,
  `settle_mark_to_oracle`, warmup restart and `settle_maintenance_fee` for both sides
  (3079–3122) before the fee, position, PnL and margin checks; the commit of both accounts,
  insurance, `c_tot` and `pnl_pos_tot` (3350–3376) before the checked updates of
  `total_open_interest` (3389), `net_lp_pos` (3398) and `lp_sum_abs` (3407).
- `withdraw`: `set_current_slot_monotonic` and `touch_account_full` before the
  `InsufficientBalance` and initial-margin checks; the capital/vault commit before the
  maintenance re-check (reverted by hand before `Err` at 2851).
- `deposit`: fee credits, insurance, vault and capital written before
  `settle_warmup_to_capital(idx)?` (cannot fail there: the index was checked).
- `touch_account_full` (local copy): settlement steps before the maintenance check.

## Swallowed errors

- `withdraw` 2826: `mark_pnl_for_position` `Err(_) => 0` (mark overflow gives zero equity).
- `account_equity_mtm_at_oracle` 2898: `Err(_) => return 0`.
- `check_conservation` 3640: `Err(_) => mark_ok = false`.
