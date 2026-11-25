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
- `FinalFOg.lean` — `SameMF` frames: the after-commit phase of a trade whose legs end with PnL 0
  keeps every account's money fields; the two accounts the commit writes.
- `FinalFOh.lean` — fee debt, equity arithmetic, fee credits stay `i128` through the settlement.
- `FinalFOi.lean` — harness 81 end to end.
- `FinalFOj.lean`, `FinalFOk.lean` — harnesses 126 and 125 as written (kernel evaluation).
- `FinalFOl.lean` — the concrete prefixes (deposits, opening trade) of 145, 146, 147.
- `FinalFOm.lean` — 145 through the funding-rate update and the accrual.
- `FinalFOn.lean` — 145, `canonical_inv` after the user's full settlement.

Build: `lake build ColadaEngine.Percolator.Kani.FinalFOi ColadaEngine.Percolator.Kani.FinalFOk
ColadaEngine.Percolator.Kani.FinalFOm` (imports the others).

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
| after-commit phase at PnL 0 (colada.rs:3428–3449) | `tradeAfter` | `tradeAfter_sameMF`, `settle_loss_nonneg`, `settle_warmup_zero`, `update_warmup_slope_sameMF`, `restartWarmupIf_sameMF`, `modAcc_sameMF` | proven | 81 |
| commit (colada.rs:3350–3416) | `tradeCommit` | `tradeCommit_accs` | proven | 81 |
| `account_equity_mtm_at_oracle` (colada.rs:2892) at PnL 0 and entry = oracle | `account_equity_mtm_at_oracle`, `Local.mark_pnl_for_position` | `mark_self`, `equity_mtm_zero` | proven | 81 |
| margin-check equity (colada.rs:3228–3250) vs committed equity | `tradeSideEquity` | `side_le`, `feeDebt_anti`, `u128_sat_sub_mono`, `u128_sat_add_zero` | proven | 81 |
| fee credits through the settlement phase (colada.rs:1190–1240) | `tradeSettle`, `Local.maintenanceFeeCharge` | `tradeSettle_flat_fcOk`, `settle_maintenance_fee_fcOk`, `maintenanceFeeCharge_fcOk`, `touch_flat_fcOk`, `mark_flat_fcOk`, `restartWarmupIf_fcOk`, `set_capital_fcOk`, `creditInsurance_fcOk`, `modAcc_fcOk` | proven | 81 |
| risk-increasing test from flat (colada.rs:3280–3297) | `tradeRiskIncreasing`, `tradeMarginRequired` | `risk_from_zero` | proven | 81 |
| `execute_trade` → `is_above_margin_bps_mtm` (colada.rs:2978, 2924) | as named | `harness81` | proven under the harness's shape (flat traders with PnL 0, fee credits `i128`) | 81 |
| harness 126 run | `h126Setup`, `h126Check` | `kani126_check`, `kani126_trade_ok`, `kani126_harness` | proven (the harness as written, kernel evaluation) | 126 |
| harness 125 runs, `dt ∈ [1, 500]` | `h125Trade`, `h125Stamp`, `h125Dt`, `h125Check` | `kani125_check`, `kani125_harness` | proven (the harness as written, kernel evaluation of all 500 values) | 125 |
| deposits + opening trade of 145–147 | `lifeSetup`, `lifeCheck` | `lifeCheck_sound`, `kani145_prefix`, `kani146_prefix`, `kani147_prefix` | proven (kernel evaluation; these steps have no symbolic input) | 145, 146, 147 (first two `canonical_inv` assertions) |
| `set_funding_rate_for_next_interval` → `accrue_funding` | as named | `canon_rate_accrue`, `kani145_through_accrue` | proven, every rate, slot and oracle | 145 ("INV after accrue_funding") |
| … → user's `touch_account_full` | `FS.touch_account_full_canon` | `pnlWrite_single`, `step_single`, `life145Facts_ok`, `kani145_user_touch` | proven, every rate and `oracle_2` (post-trade facts by kernel evaluation) | 145 ("INV after touch_account_full on traded account") |

## Harness status

| # | Harness | status | theorems | what remains |
|---|---|---|---|---|
| 80 | `proof_execute_trade_conservation` (kani.rs:3986) | proven under a stated hypothesis: every capital, size and price; hypotheses `SlabInv` before, fresh traders, open-interest room, `2·pnl_pos_tot < 2^127` (the harness's state satisfies all four) | `harness80`, `trade_touch_conserved` (FinalFOc, FinalFO) | — |
| 81 | `proof_execute_trade_margin_enforcement` (kani.rs:4036) | proven under a stated hypothesis: every capital, size and price; hypotheses: slab size `M`, fresh traders (no position, PnL 0), fee credits `i128` | `harness81` (FinalFOi) | — |
| 125 | `proof_gap5_fee_credits_trade_then_settle_bounded` (kani.rs:6701) | proven within the harness's bounds (its whole range `dt ∈ [1, 500]`, kernel evaluation): every assertion incl. `canonical_inv` | `kani125_harness` (FinalFOk); general slab part `noOp_flat_trade_slab` (FinalFOf) | `canonical_inv` for other fixtures (`PerAccountInv` through `execute_trade`, FT Open) |
| 126 | `proof_gap5_fee_credits_saturating_near_max` (kani.rs:6766) | proven within the harness's bounds (no symbolic input: the harness as written, kernel evaluation) | `kani126_harness` (FinalFOj); general slab part `noOp_flat_trade_slab` | same as 125 |
| 145 | `proof_lifecycle_trade_then_touch_full_conservation` (kani.rs:7682) | partly proven: conservation assertion for every `oracle_2` and rate; `canonical_inv` after deposits, trade (kernel) after the accrual and after the user's `touch_account_full` (every `oracle_2`, rate) | `harness145_conservation` (FinalFOd), `kani145_prefix` (FinalFOl), `kani145_through_accrue` (FinalFOm), `kani145_user_touch` (FinalFOn) | `canonical_inv` after the LP's `touch_account_full` (see Open) |
| 146 | `proof_lifecycle_trade_crash_settle_loss_conservation` (kani.rs:7754) | partly proven: `canonical_inv` after deposits and trade (kernel); conservation of mark → loss from any `SlabInv` state | `kani146_prefix` (FinalFOl), `mark_loss_conserved` (FinalFOe) | `keeper_crank` keeping `SlabInv`/`canonical_inv` (every outcome); `canonical_inv` after mark and loss |
| 147 | `proof_lifecycle_trade_warmup_withdraw_topup_conservation` (kani.rs:7813) | partly proven: `canonical_inv` after the opening trade (kernel); conservation of warmup → withdraw → top-up from any `SlabInv` state | `kani147_prefix` (FinalFOl), `warmup_withdraw_topup_conserved`, `slab_topup_conserved` (FinalFOe) | crank; `NoSat` and `canonical_inv` for the closing trade; `canonical_inv` after warmup, withdraw, top-up |
| 98 | `proof_variation_margin_no_pnl_teleport` (kani.rs:4823) | open | — | see Open |

## Open

- **145, `canonical_inv` after the LP's `touch_account_full`.** The user's settlement is proven
  (`kani145_user_touch`: after it `pnl_pos_tot` is the user's positive PnL). The LP's step needs
  `PnlPosRoom` for the sum of both traders' positive PnL, i.e. a numeric bound on the funding and
  mark PnL of both at a symbolic `oracle_2` and rate (`funding_payment_bounds`, `mark_pnl_exact`,
  Proofs/Keeper.lean). Not written in the time box.
- **146, 147 crank step.** No theorem on `main` states that `keeper_crank` keeps `SlabInv` (or
  conservation) in every outcome; `keeper_crank_V` (vault unchanged) is the only money frame.
  With such a theorem, `mark_loss_conserved` and `warmup_withdraw_topup_conserved` close the
  conservation assertions of 146 and 147.
- **147 closing trade.** `NoSat` for a fill at the oracle price between traders that hold
  positions needs the funding and mark PnL bounds (FT Open: `NoSat` from input bounds).
- **98.** Two engines, symbolic open/close prices (2·10^5 values each) and size (50 values); the
  user's capital after the close depends on each engine's haircut; no general statement attempted.
- **`canonical_inv` (`PerAccountInv`) through `execute_trade` for every state** (the general form of
  125, 126 and of the closing trade of 147): scope FT Open.

## Axioms

`#print axioms` (scratch files `ax1.lean`–`ax8.lean` under the lane TMPDIR). The kernel evaluations use `decide +kernel` (no `native_decide`, no `Lean.ofReduceBool`):

| theorem | axioms |
|---|---|
| `touch_money`, `trade_touch_conserved`, `execute_trade_checks`, `noSat_flat_oracle`, `harness80` | propext, Classical.choice, Quot.sound |
| `conservationFast_of_conserved`, `touch_flat`, `tradeSettle_flat` | propext, Quot.sound |
| `mark_flat`, `restartWarmupIf_samePnl`, `settle_maintenance_fee_samePnl` | propext |
| `touch_full_used`, `trade_accrue_touch_full_conserved`, `noSat_noOp_flat`, `harness145_conservation` | propext, Classical.choice, Quot.sound |
| `cp_of_slab` | propext, Quot.sound |
| `warmupConvertCore_used` | Quot.sound |
| `settle_warmup_used`, `mark_loss_conserved`, `slab_topup_conserved`, `warmup_withdraw_topup_conserved`, `noOp_flat_trade_slab` | propext, Classical.choice, Quot.sound |
| `tradeAfter_sameMF`, `settle_warmup_zero`, `equity_mtm_zero`, `side_le`, `harness81` | propext, Classical.choice, Quot.sound |
| `tradeCommit_accs`, `settle_loss_nonneg`, `feeDebt_anti`, `u128_sat_sub_mono`, `u128_sat_add_zero`, `tradeSettle_flat_fcOk`, `risk_from_zero` | propext, Quot.sound |
| `mark_self` | propext |
| `kani126_check`, `kani126_trade_ok`, `kani125_check`, `kani145_prefix`, `kani146_prefix`, `kani147_prefix`, `canon_rate_accrue` | propext |
| `kani126_harness`, `kani125_harness`, `lifeCheck_sound`, `kani145_through_accrue` | propext, Quot.sound |
| `life145Facts_ok` | propext |
| `step_single` | propext, Quot.sound |
| `kani145_user_touch` | propext, Classical.choice, Quot.sound |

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
- Harness 81 asserts initial margin after the trade for both sides. The trade's own check
  (`tradeMarginChecks_iff`) requires initial margin only for a side whose risk increases
  (maintenance margin otherwise); the harness's traders start flat, so both sides open and the
  check is the initial one (`risk_from_zero`). The check measures equity before the commit (fee
  credits before the fee is credited, capital clamped to `i128::MAX`); `harness81` shows the
  committed equity is never below it, so the check carries over.
- Harness 145 asserts conservation after the user's `touch_account_full` at any `oracle_2` and any
  funding rate; the proof needs no bound on either (Kani: `oracle_2 ∈ [8·10^5, 1.2·10^6]`,
  rate ∈ (−50, 50)).
