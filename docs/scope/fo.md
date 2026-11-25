# Scope FO: conservation chains through trades

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Lean files
(imported by `ColadaEngine.lean`), namespace `ColadaEngine.Percolator.FO`:

- `ColadaEngine/Percolator/Kani/FinalFO.lean` — the funding settlement moves no money; trade then
  `touch_account` of both traders is conserved.
- `FinalFOb.lean` — `SamePnl` frames: the settlement phase of a trade between flat traders writes no PnL.
- `FinalFOc.lean` — `NoSat` for a fill at the oracle price between flat traders; harness 80.
- `FinalFOd.lean` — trade → funding-rate update → `accrue_funding` → `touch_account_full`; harness 145.
- `FinalFOe.lean` — the tails of 146 and 147 after their crank step.
- `FinalFOf.lean` — `SlabInv ∧ CrankBounds` after the opening trade of 125 and 126.

Build one module: `lake build ColadaEngine.Percolator.Kani.FinalFOf` (imports the others).

The method: `execute_trade_slab` / `execute_trade_conserved` (scope FT) need `NoSat`. For the
opening trade of every harness of this scope (a `NoOpMatcher` fill, i.e. at the oracle price,
between two fresh accounts) `NoSat` is discharged from the input: flat traders get no funding or
mark PnL (`touch_flat`, `mark_flat`), the warmup restart and the maintenance fee never write PnL
(`restartWarmupIf_samePnl`, `settle_maintenance_fee_samePnl`), and a fill at the oracle price books
a trade PnL of 0 (`trade_pnl_at_oracle`), so `pnl_pos_tot` keeps its input value through the whole
trade (`tradeSettle_flat`, `noSat_flat_oracle`, `noSat_noOp_flat`). The remaining steps compose
with the existing single-account conservation lemmas (`touch_account_full_consAt`,
`settle_mark_to_oracle_cp`, `settle_loss_only_conserved`, `withdraw_conserved`, `top_up_spec`)
through `cp_of_slab` (every used slot of a `SlabInv` state satisfies `CP`).

## Table

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| `touch_account` (colada.rs:2523) | `Local.touch_account` | `touch_money` | proven | 80 (funding step) |
| `execute_trade` + `touch_account` ×2 (colada.rs:2978, 2523) | `execute_trade`, `touch_account` (keeper copy) | `trade_touch_conserved` | proven under `NoSat` + PA2 (FT's hypotheses) | 80 |
| `signed_residual` solvent flag (colada.rs:959; kani.rs:358) | `conservationFast` (FinalFF2) | `conservationFast_of_conserved` | proven | 80, 145, 146, 147 |
| funding / mark / warmup restart / maintenance fee of a flat account (colada.rs:2479, 2539, 2354, 1190) | `Local.touch_account`, `Local.settle_mark_to_oracle`, `Local.restartWarmupIf`, `Local.settle_maintenance_fee` | `touch_flat`, `mark_flat`, `update_warmup_slope_samePnl`, `restartWarmupIf_samePnl`, `maintenanceFeeCharge_samePnl`, `settle_maintenance_fee_samePnl`, `modAcc_samePnl`, `set_capital_samePnl`, `creditInsurance_samePnl` | proven | (step lemmas) |
| settlement phase of a trade (colada.rs:3079–3122) | `tradeSettle` | `tradeSettle_flat` | proven (both traders flat) | (step lemma) |
| `execute_trade` checks (colada.rs:2995–3016) | `tradeChecks` | `execute_trade_checks` | proven | (glue) |
| `NoSat` of a fill at the oracle price | `NoSat` (FT) | `noSat_flat_oracle`, `noSat_noOp_flat` | proven (flat traders, `2·pnl_pos_tot < 2^127`, OI room) | 80, 125, 126, 145 (opening trade) |
| harness 80 end to end | `execute_trade NoOpMatcher`, `touch_account` | `harness80` | proven (structural hypotheses only) | 80 |
| `touch_account_full` used slot (colada.rs:2604) | `Local.touch_account_full` | `touch_full_used` | proven | (glue) |
| `canonical_inv` → single-account facts | `SlabInv`, `CP` | `cp_of_slab` | proven | (glue) |
| trade → `set_funding_rate_for_next_interval` → `accrue_funding` → `touch_account_full` | as named | `trade_accrue_touch_full_conserved`, `harness145_conservation` | proven under FT's hypotheses (general); for the harness shape, structural hypotheses + `i128` type of PnL | 145 (conservation assertion) |
| `settle_warmup_to_capital` occupancy (colada.rs:3490) | `warmupConvertCore`, `settle_warmup_to_capital` | `warmupConvertCore_used`, `settle_warmup_used` | proven | (glue) |
| `settle_mark_to_oracle` → `settle_loss_only` (colada.rs:2539, 3458) | keeper `settle_mark_to_oracle`, `settle_loss_only` | `mark_loss_conserved` | proven from `SlabInv` after the crank | 146 (steps after the crank) |
| `settle_warmup_to_capital` → `withdraw` → `top_up_insurance_fund` (colada.rs:3490, 2747, 3573) | as named | `warmup_withdraw_topup_conserved`, `slab_topup_conserved` | proven from `SlabInv` after the closing trade | 147 (steps after the close) |
| opening `NoOpMatcher` trade, `SlabInv ∧ CrankBounds` | `execute_trade` | `noOp_flat_trade_slab` | proven (no `CommitCounted`) | 125, 126 (`canonical_inv` slab + crank-bound parts) |

## Harness status

| # | Harness | status | theorems | what remains |
|---|---|---|---|---|
| 80 | `proof_execute_trade_conservation` (kani.rs:3986) | proven for every value (under the harness's structural shape: slab invariant, fresh traders, OI room, `2·pnl_pos_tot < 2^127`) | `harness80`, `trade_touch_conserved` | — |
| 81 | `proof_execute_trade_margin_enforcement` (kani.rs:4036) | partly proven (unchanged: margin decision level, `tradeMarginChecks_iff`) | — | post-trade IM on the committed state (see Open) |
| 125 | `proof_gap5_fee_credits_trade_then_settle_bounded` (kani.rs:6701) | partly proven | `noOp_flat_trade_slab` (+ earlier fee-credit theorems) | `PerAccountInv` after the trade; the direct `last_fee_slot` write and the fee settlement for the slab part |
| 126 | `proof_gap5_fee_credits_saturating_near_max` (kani.rs:6766) | partly proven | `noOp_flat_trade_slab` (+ earlier fee-credit theorems) | `PerAccountInv` after the trade |
| 145 | `proof_lifecycle_trade_then_touch_full_conservation` (kani.rs:7682) | partly proven: conservation assertion proven | `harness145_conservation`, `trade_accrue_touch_full_conserved` | `canonical_inv` after trade / accrual / both full settlements (`PerAccountInv` through the trade) |
| 146 | `proof_lifecycle_trade_crash_settle_loss_conservation` (kani.rs:7754) | partly proven: the steps after the crank | `mark_loss_conserved` | `SlabInv` through `keeper_crank` (any outcome); `canonical_inv` clauses |
| 147 | `proof_lifecycle_trade_warmup_withdraw_topup_conservation` (kani.rs:7813) | partly proven: the steps after the closing trade | `warmup_withdraw_topup_conserved`, `slab_topup_conserved` | crank; `NoSat` for the closing trade (traders not flat); `canonical_inv` clauses |
| 98 | `proof_variation_margin_no_pnl_teleport` (kani.rs:4823) | open | — | see Open |

## Open

- **81, end to end.** Statement: for a `NoOpMatcher` trade between flat traders with PnL 0,
  `execute_trade … = .ok e' → (acct e' u).position_size ≠ 0 →
  is_above_margin_bps_mtm e' (acct e' u) o e'.params.initial_margin_bps = true` (and the same for
  the LP). Route: the margin check uses `tradeSideEquity` with the pre-commit fee credits and
  `min(capital, i128::MAX)`; on the committed state the PnL stays 0 through `tradeAfter`
  (`settleLossCore` and `warmupConvertCore` are the identity at PnL 0), the entry price is the
  oracle (mark 0) and the fee credits only rise (`tradeCommit_fee_credits`), so the post-trade
  equity is at least the checked one and the required margin is the same (both sides grow from 0:
  initial margin). Not finished in the time box.
- **146, 147 crank step.** No theorem on `main` states that `keeper_crank` keeps `SlabInv` (or
  conservation) in every outcome; `keeper_crank_V` (vault unchanged) is the only money frame.
  With such a theorem, `mark_loss_conserved` and `warmup_withdraw_topup_conserved` close the
  conservation assertions of 146 and 147.
- **147 closing trade.** `NoSat` for a fill at the oracle price between traders that hold
  positions needs the funding and mark PnL bounds (FT Open: `NoSat` from input bounds).
- **98.** Two engines, symbolic open/close prices (2·10^5 values each) and size (50 values); the
  user's capital after the close depends on each engine's haircut; no general statement attempted.
- **`canonical_inv` (`PerAccountInv`) through `execute_trade`** (125, 126, 145–147): scope FT Open.

## Axioms

`#print axioms` (scratch files `ax1.lean`–`ax4.lean` under the lane TMPDIR):

| theorem | axioms |
|---|---|
| `touch_money`, `trade_touch_conserved`, `execute_trade_checks`, `noSat_flat_oracle`, `harness80` | propext, Classical.choice, Quot.sound |
| `conservationFast_of_conserved`, `touch_flat`, `tradeSettle_flat` | propext, Quot.sound |
| `mark_flat`, `restartWarmupIf_samePnl`, `settle_maintenance_fee_samePnl` | propext |
| `touch_full_used`, `trade_accrue_touch_full_conserved`, `noSat_noOp_flat`, `harness145_conservation` | propext, Classical.choice, Quot.sound |
| `cp_of_slab` | propext, Quot.sound |
| `warmupConvertCore_used` | Quot.sound |
| `settle_warmup_used`, `mark_loss_conserved`, `slab_topup_conserved`, `warmup_withdraw_topup_conserved`, `noOp_flat_trade_slab` | propext, Classical.choice, Quot.sound |

No `sorry`, no custom axiom, no `native_decide`, no `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- `docs/scope/fd.md` (Open, 80) proposed carrying `capital_u + capital_l ≤ c_tot` through every
  step with exact `c_tot` changes. With FT's `execute_trade_conserved` (exact aggregates) the trade
  step is closed, and `touch_account` moves no money at all (`touch_money`), so the pair bound is
  not needed.
- The `NoSat` hypothesis of FT is discharged here, not assumed, for every opening trade of the
  harnesses in this scope: the earlier `CommitCounted` hypothesis (`FinalFGe.lean`) of 125, 126,
  145–147 is no longer needed for the slab invariant and conservation after that trade.
- Kani's `conservation_fast_no_funding` compares the vault with the SATURATING sum
  `c_tot + insurance`; the Lean statements prove the exact inequality, which implies it
  (`conservationFast_of_conserved`).
- Harness 145 asserts conservation after the user's `touch_account_full` at any `oracle_2` and any
  funding rate; the proof needs no bound on either (Kani: `oracle_2 ∈ [8·10^5, 1.2·10^6]`,
  rate ∈ (−50, 50)).
