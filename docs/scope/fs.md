# Scope FS: settlement of an account that holds a position keeps `canonical_inv`

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Continues
`docs/scope/fd.md` (which covers an account with no position). `CanonInv` is Q3's restatement of
Kani's `canonical_inv` (`Part2Q3.lean`: `SlabInv` ∧ `CrankBounds` ∧ `PerAccountInv`). Lean files
(imported by `ColadaEngine.lean`), namespace `ColadaEngine.Percolator.FS`:

- `ColadaEngine/Percolator/Proofs/SettleInv.lean` — imports `Kani/FinalFDc`; the hypothesis
  definitions, the funding and mark steps. Build: `lake build ColadaEngine.Percolator.Proofs.SettleInv`.
- `SettleInv2.lean` — imports `SettleInv`; the warmup restart, the loss settlement and the full settlement
  `touch_account_full`. Build: `lake build ColadaEngine.Percolator.Proofs.SettleInv2`.
- `SettleInv3.lean` — imports `SettleInv2`; `withdraw`, `settle_maintenance_fee`. Build:
  `lake build ColadaEngine.Percolator.Proofs.SettleInv3`.
- `SettleInv4.lean` — imports `SettleInv3`; the keeper model's funding, checked mark, warmup and fee
  steps equal the trading model's; the saturating mark and the best-effort fee. Build:
  `lake build ColadaEngine.Percolator.Proofs.SettleInv4`.
- `SettleInv5.lean` — imports `SettleInv4`, `Kani/Part2Q7c` (`EngM` run lemmas); the liquidation
  touch. Build: `lake build ColadaEngine.Percolator.Proofs.SettleInv5`.

## Hypotheses (each stated once, as a definition in `SettleInv.lean`)

| Definition | Statement | Why |
|---|---|---|
| `PnlPosRoom e` | `e.pnl_pos_tot ≤ 2^127` | the no-saturation hypothesis on the positive-PnL aggregate: `set_pnl` (colada.rs:894–898) adds the new positive part (an `i128`, below `2^127`) with `saturating_add` before it subtracts the old one; from an aggregate `≤ 2^127` the addition is exact. Same text as the hypothesis of harnesses 136/137 in `docs/scope/r.md`. Needed only at the states whose PnL is written. |
| `ReserveOk e i p` | `(acct e i).reserved_pnl ≤ max(p, 0)` | PA1 of `canonical_inv` (kani.rs:394) for account `i` holding PnL `p`. The full settlement and `withdraw` need it for the PnL after the mark step only. |
| `PnlOk e i p` | `ReserveOk e i p ∧ p ≠ i128::MIN` | PA1 and PA2 of `canonical_inv` (kani.rs:388–399) for the PnL a single funding or mark step writes. `touch_account_canon_iff` proves that, under `PnlPosRoom`, the invariant after the funding step holds exactly when this does. |

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `settle_account_funding` (colada.rs:2479), `touch_account` (2523) | `Local.fundingPayStep`, `Local.settle_account_funding`, `Local.touch_account` (Utilities.lean) | `FS.fundingPayStep_shape`, `FS.touch_account_shape`, `FS.touch_account_canon`, `FS.touch_account_canon_iff`, `FS.touch_account_acct` | proven | 137 `proof_touch_account_preserves_inv` (kani.rs:7267): INV, vault, `c_tot` and insurance unchanged |
| `settle_mark_to_oracle` (colada.rs:2539) | `Local.settle_mark_to_oracle` (Utilities.lean) | `FS.settle_mark_shape`, `FS.settle_mark_canon`, `FS.settle_mark_acct` | proven | 136 `proof_settle_mark_to_oracle_preserves_inv` (kani.rs:7202): INV, vault, `c_tot` and insurance unchanged |
| `set_pnl` (colada.rs:894) after a checked PnL computation | `Local.set_pnl` | `FS.pnlWrite_frame`, `FS.pnlWrite_canon`, `FS.pnlStep_acct` | proven | (step lemma) |
| `update_warmup_slope` (colada.rs:2354), the conditional restart (2624) | `Local.update_warmup_slope`, `Local.restartWarmupIf` | `FS.slope_write_canon`, `FS.restartWarmupIf_canon`, `FS.restartWarmupIf_canonBut` | proven | (step lemma) |
| `charge_maintenance` (colada.rs:1205–1240) between the PnL writes | `charge_maintenance_fee` (Fees.lean) | `FS.charge_slope`, `FS.charge_canonBut` | proven | (step lemma) |
| `settle_maintenance_fee` (colada.rs:1190) | `Local.settle_maintenance_fee` (Trading.lean) | `FS.settle_maintenance_fee_canon` (with `FD.charge_maintenance_fee_canon`, FinalFDc.lean) | proven, every position | fee step of 138 / 83 |
| `settle_warmup_to_capital` profit branch (colada.rs:3515–3562) | `warmupConvertCore`, `settle_warmup_to_capital` (Trading.lean) | `Q6.settle_warmup_positive_canon` (Part2Q6e.lean, unchanged; no position hypothesis) | proven | 87 |
| `settle_warmup_to_capital` loss branch (colada.rs:3496–3511) | `lossPayStep`, `settleLossCore`, `settle_warmup_to_capital` (Trading.lean) | `FS.lossPayStep_slab`, `FS.settleLossCore_slab`, `FS.settle_warmup_loss_canon` | proven, every loss down to `i128::MIN` | (step lemma; 88 needs PnL above `i128::MIN`, see `Q6.settle_warmup_negative_canon`) |
| the funding and mark steps between the PnL writes | as above | `FS.CanonBut`, `FS.canonBut_of_canon`, `FS.canon_of_canonBut`, `FS.setAcct_canonBut`, `FS.pnlWrite_canonBut`, `FS.touch_account_canonBut`, `FS.settle_mark_canonBut` | proven | (step lemmas: no condition on the PnL written) |
| `touch_account_full` (colada.rs:2604) | `Local.touch_account_full` (Trading.lean) | `FS.touch_account_full_canon` | proven | 138 `proof_touch_account_full_preserves_inv` (kani.rs:7327); settlement half of 83 with a position |
| `withdraw` (colada.rs:2747) | `withdraw`, `withdrawCommit` (Vault.lean) | `FS.withdraw_canon` | proven | 83 `proof_withdraw_preserves_inv` (kani.rs:4140) for every position (FD proved it for a flat account) |
| `deposit` (colada.rs:2684) | `deposit` (Vault.lean) | `FD.deposit_canon` (FinalFD.lean, unchanged) | proven | 82; `deposit` settles no funding or mark, and `FD.deposit_canon` has no position hypothesis |
| `touch_account` as the keeper calls it (colada.rs:2523; `liquidate_at_oracle`, `keeper_crank`) | `touch_account`, `settle_account_funding`, `funding_payment` (Funding.lean) | `FS.fundingPayStep_eq`, `FS.settle_account_funding_eq`, `FS.keeper_touch_account_eq`, `FS.keeper_touch_account_canon` | proven (equal to `Local.touch_account`) | funding step of 86 and 89 |
| `settle_mark_to_oracle` as the crank's force-realize step calls it (colada.rs:2539, 1340) | `settle_mark_to_oracle`, `mark_pnl_for_position` (Liquidation.lean) | `FS.mark_pnl_eq`, `FS.keeper_settle_mark_eq`, `FS.keeper_settle_mark_canon` | proven (equal to `Local.settle_mark_to_oracle`) | mark step of 89 (force realize) |
| `settle_mark_to_oracle_best_effort` (colada.rs:2574) | `settle_mark_to_oracle_best_effort` (Liquidation.lean) | `FS.settle_mark_best_effort_shape`, `FS.settle_mark_best_effort_canon`, `FS.settle_mark_best_effort_canonBut`, `FS.settle_mark_best_effort_acct` | proven | mark step of 86 |
| `update_warmup_slope` (keeper copy), `charge_maintenance`, `settle_maintenance_fee_best_effort_for_crank` (colada.rs:2354, 1190/1257) | `update_warmup_slope` (Warmup.lean), `KeeperLocal.charge_maintenance`, `KeeperLocal.settle_maintenance_fee_best_effort_for_crank` (Liquidation.lean) | `FS.keeper_update_warmup_slope_eq`, `FS.keeper_charge_eq`, `FS.fee_best_effort_canonBut` | proven | restart and fee steps of 86 |
| `touch_account_for_liquidation` (colada.rs:1362) | `KeeperLocal.touch_account_for_liquidation` (Liquidation.lean, `EngM`) | `FS.liq_touch_steps`, `FS.touch_for_liquidation_canon` | proven | first step of 86 (and of the crank's liquidation pass, 89) |
| `liquidate_at_oracle` (colada.rs:2242) after the touch | `liquidate_at_oracle` (Liquidation.lean) | — | open | 86 |
| `keeper_crank` | `keeper_crank` (Crank.lean) | — | open | 89 |

## Statements

- `FS.touch_account_canon`: `CanonInv M e → PnlPosRoom e → Local.touch_account M e i = .ok e' →
  PnlOk e i (acct e' i).pnl → CanonInv M e' ∧ is_used M e' i ∧ e'.vault = e.vault ∧
  e'.c_tot = e.c_tot ∧ e'.insurance_fund = e.insurance_fund`.
- `FS.touch_account_canon_iff`: under `CanonInv M e`, `PnlPosRoom e` and a successful
  `touch_account`, `CanonInv M e' ↔ PnlOk e i (acct e' i).pnl`.
- `FS.settle_mark_canon`: as `touch_account_canon`, for `Local.settle_mark_to_oracle M e i o`.
- `FS.touch_account_full_canon`: with `ef`, `em` the states after the settlement's funding step
  (`Local.touch_account M {e with current_slot := now} i = .ok ef`) and mark step
  (`Local.settle_mark_to_oracle M ef i o = .ok em`): `CanonInv M e → I128_MIN ≤ pnl → pnl < 2^127 →
  PnlPosRoom e → PnlPosRoom ef → PnlPosRoom em → ReserveOk e i (acct em i).pnl →
  Local.touch_account_full M e i now o = .ok et → CanonInv M et ∧ is_used M et i ∧ et.vault = e.vault`.
  Between the PnL writes the proof carries `CanonBut M e i` (`canonical_inv` with account `i`'s PA1/PA2
  open), so nothing is assumed of the PnL after funding; a loss down to `i128::MIN` after the mark
  step is settled to 0 (`settle_warmup_loss_canon`).
- `FS.settle_warmup_loss_canon`: `CanonBut M e i → is_used M e i → pnl_pos_tot ≤ u128::MAX →
  I128_MIN ≤ pnl → pnl < 0 → ReserveOk e i pnl → settle_warmup_to_capital M e i = .ok e' →
  CanonInv M e' ∧ e'.used = e.used`.
- `FS.touch_for_liquidation_canon`: with `ef` the state after the funding step
  (`Percolator.touch_account M e i = .ok ef`): `CanonInv M e → I128_MIN ≤ pnl → pnl < 2^127 →
  PnlPosRoom e → PnlPosRoom ef → (KeeperLocal.touch_account_for_liquidation M i now o).exec e =
  (.ok u, e') → PnlOk e i (acct e' i).pnl → CanonInv M e' ∧ is_used M e' i`.
- `FS.withdraw_canon`: the same hypotheses (`ReserveOk` for the PnL after mark), `withdraw M e i amount now o = .ok e'` →
  `CanonInv M e' ∧ e'.vault + amount = e.vault ∧ ∃ et, touch_account_full … = .ok et ∧
  capital' + amount = capital(et)`.

How a harness proof uses them: 136/137 — build the harness state, show `CanonInv` (the harness
assumes it), `PnlPosRoom` (its `pnl_pos_tot` is 0) and `PnlOk` for the one settled value
(`touch_account_shape` / `settle_mark_shape` give the PnL as the checked funding or mark result;
the harness bounds make it small and the reserve is 0). 138/83 — `PnlPosRoom` at `e`, `ef`, `em`
(each write moves `pnl_pos_tot` by at most the harness's PnL bound) and `ReserveOk` for `em`
(the harness reserve is 0, and `max(p, 0) ≥ 0`).
86 — the harness's account has PnL 0, no reserve and entry = oracle, `pnl_pos_tot` 0: discharge
`PnlPosRoom` at `e` and `ef` and `PnlOk` (PnL 0) and apply `touch_for_liquidation_canon` for the
touch; the closes and the fee remain. 79/80/89 call these settlement steps on accounts with
positions: each step lemma composes with the frame lemmas of `Part1P3c.lean` for the other account.

## Open

- **86** (`liquidate_at_oracle`), **89** (`keeper_crank`). Done: the keeper's funding, checked mark,
  warmup and fee steps are the trading model's, and the whole liquidation touch keeps the invariant
  (`touch_for_liquidation_canon`). Remaining for 86: the margin check, the position closes
  (`oracle_close_position_core` / `_slice_core`, which move OI, the LP aggregates and the
  insurance fund), the liquidation fee (`charge_liquidation_fee_delta`) and the fallback close.
  Remaining for 89: the crank's sweep loop over these steps (`keeper_crank`, Crank.lean).
- **79–81** (`execute_trade`): not attempted here (LEAN-FT's lane).

## Axioms

| Theorem | `#print axioms` |
|---|---|
| `FS.okOr_chkI`, `FS.pnlWrite_frame`, `FS.pnlStep_acct` | propext |
| `FS.fundingPayStep_shape` | propext, Quot.sound |
| `FS.touch_account_shape`, `FS.settle_mark_shape`, `FS.pnlWrite_canon`, `FS.modAcc_inert_canon` | propext, Classical.choice, Quot.sound |
| `FS.touch_account_canon`, `FS.touch_account_canon_iff`, `FS.settle_mark_canon` | propext, Classical.choice, Quot.sound |
| `FS.slope_write_canon`, `FS.restartWarmupIf_canon` | propext, Classical.choice, Quot.sound |
| `FS.canonBut_of_canon`, `FS.canon_of_canonBut`, `FS.charge_slope` | propext |
| `FS.setAcct_canonBut`, `FS.pnlWrite_canonBut`, `FS.touch_account_canonBut`, `FS.settle_mark_canonBut`, `FS.restartWarmupIf_canonBut`, `FS.charge_canonBut` | propext, Classical.choice, Quot.sound |
| `FS.lossPayStep_slab`, `FS.settleLossCore_slab`, `FS.settle_warmup_loss_canon` | propext, Classical.choice, Quot.sound |
| `FS.touch_account_full_canon`, `FS.withdraw_canon` | propext, Classical.choice, Quot.sound |
| `FS.mark_pnl_eq` | none |
| `FS.fundingPayStep_eq`, `FS.settle_account_funding_eq` | propext, Quot.sound |
| `FS.keeper_touch_account_eq`, `FS.keeper_touch_account_canon`, `FS.keeper_settle_mark_eq`, `FS.keeper_settle_mark_canon` | propext, Classical.choice, Quot.sound |
| `FS.keeper_charge_eq` | none (`rfl`) |
| `FS.settle_maintenance_fee_canon` | propext, Classical.choice, Quot.sound |
| `FS.liq_touch_steps` | propext |
| `FS.settle_mark_best_effort_shape`, `FS.settle_mark_best_effort_canon`, `FS.settle_mark_best_effort_canonBut`, `FS.settle_mark_best_effort_acct`, `FS.keeper_update_warmup_slope_eq`, `FS.fee_best_effort_canonBut`, `FS.touch_for_liquidation_canon` | propext, Classical.choice, Quot.sound |

No `sorry`, `native_decide`, `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- The earlier draft (`formal-aristotle2/lemmas/Colada.lean`) states no lemma on the percolator
  settlement path; nothing to compare.
- Kani's harnesses 136–138 assume `canonical_inv` on a fresh account (no reserve, PnL at most a
  few thousand) and check it after the call. The Lean statements hold for every state; they make
  explicit the two per-account conditions on the settled PnL (`PnlOk`: it covers the reserve and
  is not `i128::MIN`), which the harness settings satisfy, and `touch_account_canon_iff` shows they
  are exactly what the invariant after the funding step requires. For the full settlement only the
  reserve condition on the PnL after mark remains (`ReserveOk`).
- Q6's `settle_warmup_negative_canon` (harness 88) takes PA2 on its input; `settle_warmup_loss_canon`
  covers the same branch for every PnL down to `i128::MIN` with the account's own PA1/PA2 open.
- The model has two copies of the funding and checked mark steps (the trading copy in
  `Utilities.lean`, the keeper copy in `Funding.lean` / `Liquidation.lean`, written with `match`
  instead of `do`); `SettleInv4.lean` proves them equal for every input.
- `PnlPosRoom` is the no-saturation hypothesis of `docs/scope/r.md` (136, 137) stated once as a
  definition; the full settlement needs it at the three states whose PnL it writes.
