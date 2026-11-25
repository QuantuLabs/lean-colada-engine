# Scope FD: `percolator/tests/kani.rs` harnesses 79, 80, 81, 82, 83, 86, 89 (final round)

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Continues
`docs/scope/q3.md` and `docs/scope/q6.md`: `CanonInv` is Q3's restatement of Kani's
`canonical_inv` (`Part2Q3.lean`: wt/g's `SlabInv` ∧ `CrankBounds` ∧ `PerAccountInv`). Lean files
(imported by `ColadaEngine.lean`), namespace `ColadaEngine.Percolator.FD`:

- `ColadaEngine/Percolator/Kani/FinalFD.lean` — imports `Part2Q6e`, `Proofs/Trading.lean`,
  `Proofs/Copies.lean`; `canonical_inv` after `deposit`.
  Build: `lake build ColadaEngine.Percolator.Kani.FinalFD`.
- `FinalFDb.lean` — imports `Part2Q6b`; the exact capital credit of a deposit.
  Build: `lake build ColadaEngine.Percolator.Kani.FinalFDb`.
- `FinalFDc.lean` — imports `FinalFD`, `FinalFDb`, `Part3R2c`; `canonical_inv` through
  `touch_account_full` and `withdraw` of an account with no position.
  Build: `lake build ColadaEngine.Percolator.Kani.FinalFDc`.

Every theorem reuses the lemmas already on `main` (wt/g `setAcct_inert_inv`,
`set_capital_aggregates`, `charge_maintenance_fee_inv`/`_PAI`/`_frame`/`_keeps`,
`pay_fee_debt_from_capital_inv`/`_PAI`; Q3 `withdrawCommit_canon`; Q6
`settle_warmup_positive_canon`/`_negative_canon`, `pay_fee_debt_capital_le`; R2c
`touch_account_flat`, `settle_mark_flat`; wt/i `withdraw`/`deposit` decompositions,
`settle_warmup_to_capital_negative`, `touch_account_full_vault`).

## Functions

| Rust function (file:line) | Lean specification (model file) | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `deposit` (colada.rs:2684), fee step 2701–2725 | `deposit`, `depositFeeCore` (Vault.lean) | `FD.deposit_canon`, `FD.deposit_preSettle_canon`, `FD.depositFeeCore_frame`, `FD.pay_fee_debt_crankBounds` (FinalFD.lean); `FD.deposit_capital_exact`, `FD.depositFeeCore_noFee` (FinalFDb.lean) | proven | 82 (`proof_deposit_preserves_inv`) |
| `touch_account_full` (colada.rs:2604), `charge_maintenance` (1205–1240) | `Local.touch_account_full` (Trading.lean), `Local.maintenanceFeeCharge`, `charge_maintenance_fee` (Fees.lean) | `FD.touch_account_full_flat_canon`, `FD.touch_account_ok_funding_fits`, `FD.maintenanceFeeCharge_eq`, `FD.charge_maintenance_fee_canon`, `FD.charge_maintenance_fee_capital_le`, `FD.canon_setAcct_inert`, `FD.setAcct_setAcct_same` (FinalFDc.lean) | proven for an account with no position | 83 (settlement half) |
| `withdraw` (colada.rs:2747) | `withdraw`, `withdrawCommit` (Vault.lean) | `FD.withdraw_flat_canon`, `FD.withdraw_flat_decreases` (FinalFDc.lean) | proven for an account with no position | 83 (`proof_withdraw_preserves_inv`) |
| `execute_trade` (colada.rs:2978) | `execute_trade` (Trading.lean) | — | open | 79, 80, 81 |
| `liquidate_at_oracle` | — | — | open | 86 |
| `keeper_crank` | — | — | open | 89 |

## Harnesses

| # | Harness | kani.rs line | Lean theorem(s) | Status | Harness setting dropped | Preconditions kept |
|---|---|---|---|---|---|---|
| 82 | `proof_deposit_preserves_inv` | kani.rs:4103 | `FD.deposit_canon` (INV after deposit), `FD.deposit_capital_exact` (`cap_after == cap_before + amount`) | proven for every value (both asserts) | fresh engine, vault 10 000, amount < 100 000, `MAX_ACCOUNTS = 4` | `CanonInv` before (the harness assumes `canonical_inv`); `RiskEngine.WF`: `pnl_pos_tot ≤ u128::MAX`, account PnL an `i128`; for the exact-capital assert the harness's account: PnL 0, no fee debt, no slot since its last fee (slot 0). `deposit_canon` is stated for every PnL with the extra headroom `pnl_pos_tot + max(pnl,0) ≤ u128::MAX` (harness 87's hypothesis, colada.rs:894), which at the harness's PnL 0 is `RiskEngine.WF` |
| 83 | `proof_withdraw_preserves_inv` | kani.rs:4140 | `FD.withdraw_flat_canon` (INV after withdraw, vault − amount, capital = settled capital − amount), `FD.withdraw_flat_decreases` (`cap_after < cap_before`, `vault < vault_before`), `FD.touch_account_full_flat_canon` (settlement) | proven for every value, harness setting kept: an account with no position | capital 10 000, amount < 5 000, vault 100 000, price 1e6, slot 100, `MAX_ACCOUNTS = 4` | `CanonInv` before; the account has no position (the harness's fresh account) and, for `cap_after < cap_before`, no profit (harness PnL 0); `RiskEngine.WF` as for 82; the same headroom as 82 (vacuous at PnL ≤ 0) |
| 79 | `proof_execute_trade_preserves_inv` | kani.rs:3920 | (unchanged: wt/i `execute_trade_positions`) | partly proven | – | – |
| 80 | `proof_execute_trade_conservation` | kani.rs:3986 | (unchanged: wt/i `execute_trade_vault`) | partly proven | – | – |
| 81 | `proof_execute_trade_margin_enforcement` | kani.rs:4036 | (unchanged: wt/i `tradeMarginChecks_iff`) | partly proven | – | – |
| 86 | `proof_liquidate_preserves_inv` | kani.rs:4282 | – | open | – | – |
| 89 | `proof_keeper_crank_preserves_inv` | kani.rs:4416 | – | open | – | – |

## Open

- **83 with a position**: `CanonInv` through `touch_account_full` when the account holds a
  position. Statement: `CanonInv M e → is_used M e i → Local.touch_account_full M e i now o = .ok et →
  CanonInv M et`. Not attempted: the funding (`settle_account_funding`) and mark
  (`settle_mark_to_oracle`) steps move PnL through `set_pnl`, which needs a `pnl_pos_tot` headroom
  hypothesis on each intermediate state, and `restartWarmupIf` then recomputes the warmup slope
  (the `warmup_slope_per_step ≠ u128::MAX` part of `PerAcct` would have to be shown for
  `update_warmup_slope`'s result). The flat case covers the harness.
- **79, 80, 81 (trade)**: `CanonInv M e → execute_trade M m e l u now o d = .ok e' → CanonInv M e'`
  and, for 80, `Conservation` after the trade and two `touch_account`s. Not attempted in this
  round: `execute_trade` runs `touch_account_full`-like settlement on both legs with positions
  (the open item above), then fees, both legs' position/PnL writes and the OI/LP aggregates.
  81's end-to-end initial-margin assertion additionally needs `tradeMarginChecks_iff` tied to
  `is_above_margin_bps_mtm` on the committed state.
- **80, the route that avoids `CanonInv`**: Kani's assertion is only
  `c_tot + insurance ≤ vault` after the trade and two `touch_account`s. Statement to prove:
  `u ≠ l → c_tot + insurance ≤ vault → (acct e u).capital + (acct e l).capital ≤ c_tot →
  vault < 2^128 → execute_trade M m e l u now o d = .ok e' → touch_account M e' u = .ok e1 →
  touch_account M e1 l = .ok e2 → c_tot₂ + insurance₂ ≤ vault₂`. The per-account `ConsAt`/`TInv`
  lemmas (wt/i, R3b) carry `capital_i ≤ c_tot` for ONE account; each step on `u` must also keep
  `capital_u + capital_l ≤ c_tot`, which needs every step lemma restated with the exact
  `c_tot` change (`c_tot' + capital_i = c_tot + capital_i'`, true without saturation: decreases are
  bounded by `capital_i ≤ c_tot`, the profit conversion by the vault surplus). With
  `Part1P3c`'s frame lemmas (`tradeSettle_fr`, `tradeCommit_fr`, `tradeAfter_fr`) for the other
  account, this is the shortest path; not done in this round.
- **86 (liquidation), 89 (keeper crank)**: not started; both settle accounts with positions (the
  first open item) and 89 iterates over the slab.

## Axioms

| Theorem | `#print axioms` |
|---|---|
| `FD.depositFeeCore_frame`, `FD.depositFeeCore_noFee` | propext, Quot.sound |
| `FD.deposit_preSettle_canon`, `FD.deposit_canon` | propext, Classical.choice, Quot.sound |
| `FD.deposit_capital_exact` | propext, Classical.choice, Quot.sound |
| `FD.pay_fee_debt_crankBounds` | none |
| `FD.setAcct_setAcct_same` | propext |
| `FD.maintenanceFeeCharge_eq`, `FD.charge_maintenance_fee_capital_le` | propext, Quot.sound |
| `FD.touch_account_ok_funding_fits` | propext |
| `FD.canon_setAcct_inert`, `FD.charge_maintenance_fee_canon` | propext, Classical.choice, Quot.sound |
| `FD.touch_account_full_flat_canon`, `FD.withdraw_flat_canon`, `FD.withdraw_flat_decreases` | propext, Classical.choice, Quot.sound |

No `sorry`, `native_decide`, `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- 83: Kani's `cap_after < cap_before` compares with the capital before the call, but `withdraw`
  first settles the account (`touch_account_full`), which can convert matured profit into capital.
  The statement proven for every account is relative to the settled capital
  (`FD.withdraw_flat_canon`: `cap_after + amount = cap_settled`); the comparison with the capital
  before the call holds for an account without profit (`FD.withdraw_flat_decreases`), which is the
  harness's account.
- 82: Kani's `cap_after == cap_before + amount` holds only when no maintenance fee is due and there
  is no fee debt (the harness's fresh account at slot 0); otherwise the fee is paid into insurance
  first, and `capital + insurance` rises by exactly `amount` (`Q6.deposit_flat_money`).
- The model's `touch_account_full` uses its own maintenance-fee charge (`Local.maintenanceFeeCharge`,
  one account write); it is proven equal to `charge_maintenance_fee` (`Fees.lean`, two writes) on
  every slot inside the slab (`FD.maintenanceFeeCharge_eq`), so wt/g's fee lemmas apply.
