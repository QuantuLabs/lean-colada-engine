# Scope P: Kani harnesses 1–49 of `percolator/tests/kani.rs`

Rust: `colada-engine/percolator` (crate at 5a45cbd). Harnesses are numbered in file order (`grep -n "kani::proof" -A3`). Lean: `ColadaEngine/Percolator/Kani/Part1a.lean` (width lemmas), `Part1b.lean` (warmup, over `Warmup.lean`), `Part1c.lean` (equity, crank gates, insurance, deposit and withdrawal frames, over `Utilities`/`Trading`/`Vault`), `Part1d.lean` (loss settlement, funding and warmup frames, over the same model).

Every theorem is about the executable model the differential test runs, for every `MAX_ACCOUNTS` (no theorem fixes `M`) and every value; Kani's search bounds are dropped. Part b and parts c/d sit on two model islands that cannot be imported together yet (see Differences).

| # | Harness | Rust line | Lean theorem | Status | Assumptions dropped | Assumptions kept | Note |
|---|---|---|---|---|---|---|---|
| 1 | `fast_i2_deposit_preserves_conservation` | kani.rs:601 | — | open | — | — | Needs: c_tot stays Σ capital through settlement, and the haircut bound y ≤ vault − c_tot − insurance for the profit conversion (the "covered profit is backed" lemma). See Open. |
| 2 | `fast_i2_withdraw_preserves_conservation` | kani.rs:625 | — | open | — | — | As 1, plus every write of `touch_account_full`. See Open. |
| 3 | `i5_warmup_determinism` | kani.rs:662 | — | vacuous | `amount`, `pnl`, `reserved`, `slope`, `slots` ranges | — | Calls the same pure function twice on the same state. Every Lean function is deterministic, so the statement is `rfl` and says nothing; not committed as a theorem. |
| 4 | `i5_warmup_monotonicity` | kani.rs:691 | `i5_warmup_monotonicity` (1b) | proven | pnl < 10 000, slope < 100, slots < 200, fresh engine | same warmup period on both sides (a parameter no clock step changes) | Also given for the h-island copy by `withdrawable_pnl_mono` (wt/h). |
| 5 | `i5_warmup_bounded_by_pnl` | kani.rs:724 | `i5_warmup_bounded_by_pnl` (1b) | proven | all ranges | `Account.WF` (pnl is an i128) | Stated as withdrawable ≤ max(0, pnl − reserved). |
| 6 | `i7_user_isolation_deposit` | kani.rs:760 | `deposit_frame` (1c) | proven | amounts < 10 000, two fresh users, slot 0 | none (the success of `deposit` is the hypothesis) | Every other account is unchanged bit for bit, not only capital and PnL. |
| 7 | `i7_user_isolation_withdrawal` | kani.rs:804 | `withdraw_frame` (1c) | proven | amounts, fresh users, slot 0, oracle 10^6 | none |  |
| 8 | `i8_equity_with_positive_pnl` | kani.rs:852 | `i8_equity_with_positive_pnl`, `account_equity_exact` (1c) | proven | principal < 10 000, pnl < 10 000 | `Account.WF` (u128 capital, i128 pnl) |  |
| 9 | `i8_equity_with_negative_pnl` | kani.rs:874 | `i8_equity_with_negative_pnl`, `account_equity_exact` (1c) | proven | principal < 10 000, pnl > −10 000 | `Account.WF` | The harness's expected value is FALSE once capital ≥ 2^127 (cast wraps): see Differences. |
| 10 | `withdrawal_requires_sufficient_balance` | kani.rs:910 | `withdraw_frame` (1c) | proven | principal < 10 000, withdraw < 20 000, fresh engine | none | General form: a successful withdrawal never exceeds the capital held AFTER full settlement. The exact error variant (`InsufficientBalance`) needs the earlier gates to pass; not restated. |
| 11 | `pnl_withdrawal_requires_warmup` | kani.rs:936 | `nothing_vests_at_start` (1b) | proven (first half) / open (second half) | pnl, withdraw ranges, slope 10, slot 0 | warmup period > 0 (period 0 means no warmup by design) | Second half (the withdrawal fails) needs the capital after `touch_account_full` with positive PnL; `withdraw_frame` bounds the payout by the settled capital, but the settled capital is not computed here. |
| 12 | `saturating_arithmetic_prevents_overflow` | kani.rs:979 | `saturating_add_ge`, `saturating_sub_le` (1a) | proven | none (Kani already took every u128) | operands are u128 (`InU 128`) | Kani proves this for the Rust primitive; here it is proved for the model helpers `u128_sat_add`/`u128_sat_sub` that every spec uses. |
| 13 | `zero_pnl_withdrawable_is_zero` | kani.rs:1002 | `withdrawable_zero_of_nonpos` (1b) | proven | slot 1000 | none |  |
| 14 | `negative_pnl_withdrawable_is_zero` | kani.rs:1017 | `withdrawable_zero_of_nonpos` (1b) | proven | pnl > −10 000, slot 1000 | none |  |
| 15 | `funding_p1_settlement_idempotent` | kani.rs:1039 | `touch_account_idempotent` (wt/h, Percolator/Proofs/Keeper.lean) | reused | — | — | Settled on the h-island model by scope H; not re-proved here. |
| 16 | `funding_p2_never_touches_principal` | kani.rs:1086 | `funding_never_touches_principal` (1d) | proven | principal < 10^6, |position| < 10^6, |ΔF| < 10^9, position ≠ i128::MIN | none |  |
| 17 | `funding_p3_bounded_drift_between_opposite_positions` | kani.rs:1121 | `funding_payment_bounds`, `funding_zero_sum` (wt/h) | reused | — | — | Settled by scope H (drift ≤ 1, not 2). |
| 18 | `funding_p4_settle_before_position_change` | kani.rs:1175 | — | open | — | — | Not attempted (execute_trade path). |
| 19 | `funding_p5_bounded_operations_no_overflow` | kani.rs:1221 | — | open | — | — | Not attempted (no-overflow over the h-island funding). |
| 20 | `funding_zero_position_no_change` | kani.rs:1269 | `funding_zero_position_no_change` (1d) | proven | |pnl| < 10^6, |ΔF| < 10^9 | none |  |
| 21 | `proof_warmup_slope_nonzero_when_positive_pnl` | kani.rs:1307 | `warmup_slope_floor` (1b) | proven | pnl < 10 000, capital 10 000, period 100, reserved 0 | slot inside the slab (`is_used` + `RiskEngine.WF`), `Account.WF`, period > 0 | Also proves slope·T ≤ avail < (slope+1)·T and that the clock restarts now. |
| 22 | `fast_frame_touch_account_only_mutates_one_account` | kani.rs:1346 | `touch_account_frame` (1d) | proven | |position| < 1 000, |ΔF| < 10^6 | none | Other accounts, vault, insurance, own capital and position unchanged. |
| 23 | `fast_frame_deposit_only_mutates_one_account_vault_and_warmup` | kani.rs:1410 | `deposit_frame` (1c) | proven | amount < 10 000 | none | Kani's "insurance unchanged" is dropped: true only because `test_params` sets the maintenance fee to 0. With a fee, deposit pays accrued fee debt into insurance first (by design). |
| 24 | `fast_frame_withdraw_only_mutates_one_account_vault_and_warmup` | kani.rs:1455 | `withdraw_frame` (1c) | proven | amounts < 10 000 | none |  |
| 25 | `fast_frame_execute_trade_only_mutates_two_accounts` | kani.rs:1502 | — | open | — | — | Not attempted (execute_trade frame). |
| 26 | `fast_frame_settle_warmup_only_mutates_one_account_and_warmup_globals` | kani.rs:1565 | `settle_warmup_frame` (1d) | proven | capital < 5 000, pnl < 2 000, slope < 100, slots < 200 | none |  |
| 27 | `fast_frame_update_warmup_slope_only_mutates_one_account` | kani.rs:1610 | `update_warmup_slope_frame` (1b) | proven | pnl < 10 000 | none | All engine fields but `accounts` are equal; account `idx` keeps capital, PnL, position. |
| 28 | `fast_valid_preserved_by_deposit` | kani.rs:1664 | — | open | — | — | Needs the conservation lemma of harness 1. |
| 29 | `fast_valid_preserved_by_withdraw` | kani.rs:1684 | — | open | — | — | Needs the conservation lemma of harness 2. |
| 30 | `fast_valid_preserved_by_execute_trade` | kani.rs:1709 | — | open | — | — | Not attempted. |
| 31 | `fast_valid_preserved_by_settle_warmup_to_capital` | kani.rs:1741 | — | open | — | — | Needs the haircut backing lemma (profit conversion). |
| 32 | `fast_valid_preserved_by_top_up_insurance_fund` | kani.rs:1786 | `top_up_preserves_conservation` (1c) | proven | amount range | conservation before the call | Also: the surplus vault − (c_tot + insurance) is unchanged. |
| 33 | `fast_neg_pnl_settles_into_capital_independent_of_warm_cap` | kani.rs:1819 | `neg_pnl_settles_immediately` (1d) | proven | capital < 10 000, loss < 10 000 | slot in slab, `Account.WF` |  |
| 34 | `fast_withdraw_cannot_bypass_losses_when_position_zero` | kani.rs:1861 | `withdraw_cannot_bypass_loss`, `touch_full_flat_loss` (1f) | proven | capital < 5 000, loss < capital, slot 0, oracle 10^6, slope 0, vault = capital | flat account (the harness's setting: with a position the mark can add profit), `Account.WF` | Payout ≤ capital − min(loss, capital) for every capital and loss, including loss > capital. |
| 35 | `fast_neg_pnl_after_settle_implies_zero_capital` | kani.rs:1899 |  `neg_pnl_settles_immediately` (1d) | vacuous | capital < 10 000, loss < 20 000 | slot in slab, `Account.WF` | Proven in the stronger form pnl' = 0: the premise "pnl < 0 after settle" is never reached, so Kani's implication is vacuously true on every input. |
| 36 | `neg_pnl_settlement_does_not_depend_on_elapsed_or_slope` | kani.rs:1933 | `neg_pnl_settles_immediately` (1d) | proven | elapsed < 10^6 and the rest | slot in slab, `Account.WF` | The result formula does not mention slope, start slot or clock. |
| 37 | `withdraw_calls_settle_enforces_pnl_or_zero_capital_post` | kani.rs:1979 | `withdraw_leaves_no_loss`, `touch_full_pnl_nonneg` (1f) | proven (Ok path) | capital, loss, amount ranges | none | PnL ≥ 0 after every successful withdrawal (first disjunct). Kani also checks the state after an `Err` (the Rust has mutated it); on Solana an `Err` rolls the transaction back and the model returns the error only, so that half is not stated. |
| 38 | `fast_maintenance_margin_uses_equity_including_negative_pnl` | kani.rs:2023 | — | open | — | — | Not attempted (mtm equity). |
| 39 | `fast_account_equity_computes_correctly` | kani.rs:2085 | `account_equity_exact` (1c) | proven | capital < 10^6, |pnl| < 10^6 | `Account.WF` | The harness's expected value is FALSE once capital > i128::MAX: see Differences. |
| 40 | `withdraw_im_check_blocks_when_equity_after_withdraw_below_im` | kani.rs:2137 | `withdraw_keeps_margin` (1f) | proven | the single concrete vector (capital 150, position 1000, withdraw 60) | none | General: a successful withdrawal with an open position passed the IM check, and the RESULT state is strictly above maintenance margin at the oracle price. The IM half restates the guard; the maintenance half is about the output state. |
| 41 | `neg_pnl_is_realized_immediately_by_settle` | kani.rs:2170 | `neg_pnl_settles_immediately` (1d) | proven | capital, loss ranges | slot in slab, `Account.WF` |  |
| 42 | `proof_fee_credits_never_inflate_from_settle` | kani.rs:2215 | — | FALSE on the model (faithful) | fee 1/slot (test_params_with_maintenance_fee), slot 216 000 | — | Counter-example: `maintenance_fee_per_slot = 2^127`, one slot elapsed, credits 0, capital 1000 → credits become 2^127 − 1 (`due as i128` wraps negative, colada.rs:1218). See result.md Findings. Also: with pre-existing fee debt, settlement repays it from capital and credits rise (money-neutral, but the harness's wording is false). |
| 43 | `proof_settle_maintenance_deducts_correctly` | kani.rs:2246 | — | FALSE on the model outside its bounds | fee 1/slot, slot 10 000, capital 20 000 | — | Same counter-example as 42: with `fee·dt ≥ 2^127` nothing is deducted from capital and insurance receives 0. |
| 44 | `proof_keeper_crank_advances_slot_monotonically` | kani.rs:2285 | — | open | — | — | Not attempted (keeper_crank, h island). |
| 45 | `proof_keeper_crank_best_effort_settle` | kani.rs:2338 | — | open | — | — | Not attempted. |
| 46 | `proof_close_account_requires_flat_and_paid` | kani.rs:2368 | `close_account_requires_flat` (1e) | proven (the failure half) | position 100 / fee −50 / pnl 1 cases, slot 0 | none (holds for every settlement function passed in) | A successful close implies, after settlement: position 0, PnL exactly 0, payout = settled capital ≤ vault, vault drops by the payout. Kani's success half (flat, pnl 0 ⇒ Ok) depends on `touch_account_full` succeeding and capital ≤ vault: open. |
| 47 | `proof_total_open_interest_initial` | kani.rs:2423 | `new_engine_empty` (1e) | proven | M = 4, one parameter set | `RiskEngine.new` succeeded | Stronger: OI, c_tot, insurance, vault, pnl_pos_tot all 0 and no slot is used. Mostly a constructor readout; the bitmap half is the only part with content. |
| 48 | `proof_require_fresh_crank_gates_stale` | kani.rs:2437 | `require_fresh_crank_gates_stale` (1c) | proven | now < u64::MAX − 1000, fixed last/staleness | u64 slots | Exact characterisation without saturation: refused iff now > last + staleness. |
| 49 | `proof_stale_crank_blocks_withdraw` | kani.rs:2469 | `stale_crank_blocks_withdraw` (1c) | proven | stale_slot range, fixed last/staleness | clock not backwards, valid oracle, u64 slots (each is an earlier gate with its own error) | Result is exactly `Unauthorized`, before any balance is touched. |

## Open

- **1, 2, 28, 29, 31 (conservation through deposit / withdraw / settlement).** The field-level
  inequality `c_tot + insurance ≤ vault` is NOT preserved by the model functions on their own: the
  fee sweep (`pay_fee_debt_from_capital`) does `c_tot ⊖ pay` (saturating) and `insurance + pay`,
  which raises `c_tot + insurance` when `c_tot < capital_i`; the profit conversion adds
  `y = ⌊x·h_num/h_den⌋` to capital, which stays below the residual only when
  `x ≤ h_den = pnl_pos_tot`. Both need the aggregate invariants `capital_i ≤ c_tot` and
  `max(pnl_i, 0) ≤ pnl_pos_tot` (wt/g's `AggregatesExact`), carried through every intermediate state.
  Statement tried: `deposit M e idx amount now = .ok e' → c_tot+ins ≤ vault → same for e'`. Stuck
  at the missing invariant, not at arithmetic.
- **11 second half, 18, 19, 25, 30, 38, 44, 45, 46 success half**: not attempted in the time box.
- **42/43 positive form**: `settle_maintenance_fee … = .ok (e', _) → fee_credits' ≤ max(fee_credits, 0)`
  should hold under the extra precondition `maintenance_fee_per_slot · dt < 2^127`; not proved.

## Axioms

`#print axioms` for all 106 theorems of Part1a–f (scratch files under the lane TMPDIR): 43 depend
on `[propext, Quot.sound]`, 45 on `[propext]`, 17 on none, 1 on `[propext, Classical.choice,
Quot.sound]` (Lean's standard three). No `bv_decide`, no `native_decide`, no `sorry`, no
`ofReduceBool`, no `trustCompiler`.

Overlap note: wt/i landed (922da10, after these were proved) its own "withdrawal pays at most
settled capital, exact vault debit, margin kept"; `withdraw_frame`/`withdraw_keeps_margin` here
additionally give the frame (every other account unchanged) and the post-state margin, and both now
go through wt/i's `withdrawCommit` stage (`withdrawCommit_ok`).

## Differences found between the Rust and the earlier draft or the Kani statements

1. **Harness 9 oracle** `(principal as i128).saturating_add(pnl)`: wraps for capital ≥ 2^127
   (capital 2^127, pnl −1: engine 2^127 − 1, oracle 0). Engine right, harness wrong beyond its bounds.
2. **Harness 39 oracle** `u128_to_i128_clamped(capital).saturating_add(pnl)`: caps at i128::MAX
   (capital 2^128 − 1, pnl 0: engine 2^128 − 1, oracle 2^127 − 1). Engine right.
3. **Harness 35** is vacuous: settlement always leaves PnL exactly 0 after a loss, so `pnl < 0 ⇒ …`
   never fires.
4. **Harness 3** is vacuous (pure function compared with itself).
5. **Harness 23**'s "insurance unchanged" relies on the zero maintenance fee of `test_params`.
6. **Harnesses 42/43**: false for `maintenance_fee_per_slot · dt ≥ 2^127` because of the `due as i128`
   cast at colada.rs:1218 (also 1283 and 2715); the crate never bounds `maintenance_fee_per_slot`
   (`sanitize_params`, colada.rs:657).
7. **Model packaging**: part 1b is proved over the wt/h copies, now in
   `ColadaEngine.Percolator.KeeperLocal` (`warmup_cap_for`, `acct`, `setAcct`); parts 1c–1f over the
   wt/i copies in `ColadaEngine.Percolator.Local`; part 1e over the wt/g `Fees.lean` side. Since the
   integration commit f73a75c all of them build together from `ColadaEngine.lean`.
