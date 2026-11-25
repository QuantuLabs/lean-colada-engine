# Scope FQ2: `keeper_crank` from caller-checkable bounds, and at sweep completion

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Continues
`docs/scope/fq.md` (the crank keeps `CanonInv` given an invariant `R` its visit keeps, for a sweep
not completing in the call). This scope gives a concrete `R` (a PnL budget), proves that every
settlement step of the crank keeps it from every state (no room assumed), discharges the prologue's
funding accrual from a bound on the engine before the call, and states what holds when the sweep
completes. Lean files (imported by `ColadaEngine.lean`), namespace `ColadaEngine.Percolator.FQ2`:

- `ColadaEngine/Percolator/Proofs/CrankFull.lean` — imports `Proofs/CrankCanon8`,
  `Proofs/LiqCanon5`; the budget (`AcctBudget`, `CrankBudget`) and the frame `BFr` the settlement
  writes keep. Build: `lake build ColadaEngine.Percolator.Proofs.CrankFull`.
- `CrankFull2.lean` — imports `CrankFull`; the budget bounds `pnl_pos_tot` below `2^127`; the
  maintenance fee keeps the budget. Build: `lake build ColadaEngine.Percolator.Proofs.CrankFull2`.
- `CrankFull3.lean` — imports `CrankFull2`; funding (`touch_account`) and warmup keep
  `CanonInv ∧ CrankBudget` from every state satisfying both. Build:
  `lake build ColadaEngine.Percolator.Proofs.CrankFull3`.
- `CrankFull4.lean` — imports `CrankFull3`; the prologue's accrual against `StartBudget`; one
  visit given `CloseSteps`. Build: `lake build ColadaEngine.Percolator.Proofs.CrankFull4`.
- `CrankFull5.lean` — imports `CrankFull4`; `keeper_crank` with one predicate before the accrual
  and one after it. Build: `lake build ColadaEngine.Percolator.Proofs.CrankFull5`.
- `CrankFull6.lean` — imports `CrankFull5`; `keeper_crank` from `StartBudget`, sweep not completing.
  Build: `lake build ColadaEngine.Percolator.Proofs.CrankFull6`.
- `CrankFull7.lean` — imports `CrankFull6`; the dust collection commutes with a write of
  `lp_max_abs` and `lp_max_abs_sweep`; the state after the completion step and the dust collection.
  Build: `lake build ColadaEngine.Percolator.Proofs.CrankFull7`.
- `CrankFull8.lean` — imports `CrankFull7`; `keeper_crank`, both outcomes of the sweep. Build:
  `lake build ColadaEngine.Percolator.Proofs.CrankFull8`.

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status (proven / open) | Kani harness it settles (name) |
|---|---|---|---|---|
| `settle_maintenance_fee_best_effort_for_crank` (colada.rs:1257), from the caller (1745) and the visit (1783) | `settle_maintenance_fee_best_effort_for_crank` (Fees.lean:54) | `FQ2.bfr_charge`, `FQ2.budget_fee` | proven for every value (the fee moves capital, fee credits and insurance; PnL, position, entry, snapshot and reserve unchanged) | fee steps of 89 `proof_keeper_crank_preserves_inv`, 97 `proof_crank_with_funding_preserves_inv` |
| `settle_account_funding` (colada.rs:2479; payment 2486–2517) through `touch_account` (2523) in the visit (1785) | `fundingPayStep` (Utilities.lean:200), `touch_account` (Funding.lean) | `FQ2.fundingPayStep_bound`, `FQ2.budget_of_write`, `FQ2.budget_touch` | proven for every state satisfying `CanonInv ∧ CrankBudget` | funding step of 89, 97 |
| `settle_warmup_to_capital_for_crank` (colada.rs:1310) in the visit (1786) | `KeeperLocal.settle_warmup_to_capital_for_crank` (Warmup.lean) | `FQ2.bfr_warmupConvert`, `FQ2.budget_warmup` | proven for every state satisfying `CanonInv ∧ CrankBudget` | warmup step of 89, 97 |
| visit prefix: funding then warmup (colada.rs:1785–1786) | — | `FQ2.room_of_budget`, `FQ2.prefix_budget` | proven for every state satisfying `CanonInv ∧ CrankBudget`: the room FQ assumed (`VisitRoom`) follows from the budget | 89, 97 |
| `accrue_funding` (colada.rs:2400) in the prologue (1730) | `accrue_funding` (Funding.lean:27) | `FQ2.funding_delta_abs`, `FQ2.accrue_budget` | proven for every value (the index moves by at most `accrualMax`) | prologue of 97 |
| `crank_visit` (colada.rs:1773–1858) | `crank_visit` (Crank.lean:131) | `FQ2.crank_visit_budget` | proven given `CloseSteps` | 89 |
| `keeper_crank` (colada.rs:1703), sweep not completing | `keeper_crank` (Crank.lean:201) | `FQ2.keeper_crank_canon2`, `FQ2.keeper_crank_canon_budget` | proven from `StartBudget`; single hypothesis `CloseSteps` | 89, 97; crank step of 95 `proof_sequence_deposit_crank_withdraw`, 118 `proof_gap3_conservation_crank_funding_positions` |
| `garbage_collect_dust` (colada.rs:1568) | `garbage_collect_dust` (Fees.lean:268), `KeeperLocal.garbage_collect_dust` (Crank.lean:75) | `FQ2.gc_lp`, `FQ2.gc_lp_frame`, `FQ2.gc_pure_canon` | proven for every value (never reads or writes `lp_max_abs`, `lp_max_abs_sweep`) | GC step of 89 |
| sweep completion (colada.rs:1872–1876) then the dust collection (1879) | `keeper_crank`'s `if s.sweep_complete` (Crank.lean:226–230) | `FQ2.sweep_done_post`, `FQ2.keeper_crank_post`, `FQ2.keeper_crank_budget_post` | proven: `lp_max_abs = lp_max_abs_sweep` and `CanonInvLpFree` | completing sweep of 89 |
| `liquidate_at_oracle` (colada.rs:2242), `touch_account_for_liquidation` (1362), `touch_account_for_force_realize` (1340), `oracle_close_position_core` (2162) inside the visit (1793–1847) | Liquidation.lean:352, Fees.lean:116, Fees.lean:100, Liquidation.lean:186 (the crank's copies in `KeeperLocal`) | — (hypothesis `CloseSteps`) | open | 86 `proof_liquidate_preserves_inv`, liquidation steps of 89 |
| `SlabInv` / conservation through the crank | — | — | open (not started) | 145 `proof_lifecycle_trade_then_touch_full_conservation`, 146 `proof_lifecycle_trade_crash_settle_loss_conservation`, 147 `proof_lifecycle_trade_warmup_withdraw_topup_conservation` |

## Hypotheses (each stated once)

| Name | Statement | Where Rust enforces it |
|---|---|---|
| `hpow`, `hM16` | `∃ k, M = 2^k`, `M ≤ u16::MAX` | `MAX_ACCOUNTS` compile-time assertion (colada.rs:41); slots are `u16`. |
| `StartBudget M B o now E` (CrankFull4) | `(M + 1) × B ≤ 2^127`, and every used account of `E` has `reserved_pnl = 0`, `|position| ≤ MAX_POSITION_ABS`, `entry_price ≤ MAX_ORACLE_PRICE`, and `|pnl| + ⌈|position| × (|F − snapshot| + accrualMax E now o) / 10^6⌉ + ⌊|position| × |o − entry| / 10^6⌋ ≤ B`, where `F` is the global funding index and `accrualMax E now o = o × |stored rate| × (now − last_funding_slot) / 10_000` | The position bound: `execute_trade` (colada.rs:3161–3162). The entry bound: every write of `entry_price` (2192, 2546, 2566, 2580, 2596, 3357, 3363) stores an oracle price, which the public entry points check against `MAX_ORACLE_PRICE` (1712, 2254, 2410, 2758, 2999). The zero reserve: only `set_reserved_pnl` (1407) writes a nonzero reserve. The inequality on `B` is not checked by Rust: it is computable by the caller from the engine before the call (positions, entries, snapshots, PnL, index, stored rate, last funding slot, `now`, `o`); when it fails, the saturating add of `set_pnl` (894–898) can be reached and `CanonInv` is not claimed. |
| `CloseSteps M B now o` (CrankFull4) | for every slot `idx` and state `E` with `CanonInv M E ∧ CrankBudget M B o E`, every exit of `liquidate_at_oracle M idx now o`, `KeeperLocal.touch_account_for_liquidation M idx now o`, `KeeperLocal.touch_account_for_force_realize M idx now o`, `oracle_close_position_core M idx o` that is not a panic ends in a state satisfying `CanonInv M ∧ CrankBudget M B o` | not a Rust precondition: the remaining proof obligation (see Open). |

`CrankBudget M B o e` (CrankFull, the invariant the crank carries after the accrual):
`(M + 1) × B ≤ 2^127 ∧ ∀ used i, AcctBudget B o F (acct e i)`, with `AcctBudget` as above but with
`fundGain F a = ⌈|position| × |F − snapshot| / 10^6⌉` at the current index `F`.

## Statements

- `FQ2.budget_room`: `CanonInv M e → CrankBudget M B o e → e.pnl_pos_tot < 2^127`.
- `FQ2.fundingPayStep_bound`: `fundingPayStep e i dF = .ok e1 → e1 = e ∨ ∃ p, e1 = set_pnl e i p ∧
  |p − pnl_i| ≤ ⌈|position_i| × |dF| / 10^6⌉` (`Local.set_pnl`, `Local.acc`).
- `FQ2.budget_touch`: `CanonInv M E1 → CrankBudget M B o E1 → touch_account M E1 idx = .ok E2 →
  CrankBudget M B o E2`.
- `FQ2.prefix_budget`: `CanonInv M E1 → CrankBudget M B o E1 → (E2 = E1 ∨ touch_account M E1 idx =
  .ok E2) → CanonInv M W ∧ CrankBudget M B o W` where
  `W = KeeperLocal.settle_warmup_to_capital_for_crank M E2 idx`.
- `FQ2.budget_fee`: `CanonInv M e → CrankBudget M B o e → is_used M e i →
  settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', p) → CrankBudget M B o e'`.
- `FQ2.accrue_budget`: `StartBudget M B o now e → accrue_funding e now o = .ok e1 →
  CrankBudget M B o e1`.
- `FQ2.crank_visit_budget`: `CloseSteps M B now o → CanonInv M E ∧ CrankBudget M B o E →
  OkS (crank_visit M idx now o fra s) E (CanonInv M ∧ CrankBudget M B o)`.
- `FQ2.keeper_crank_canon_budget`: `(∃ k, M = 2^k) → M ≤ U16_MAX → CloseSteps M B now o →
  CanonInv M E → StartBudget M B o now E → OkR (keeper_crank M caller now o rate ap) E
  (fun out E' => out.sweep_complete = false → CanonInv M E')`.
- `FQ2.gc_lp`: `garbage_collect_dust M (setLp L S e) = (setLp L S (garbage_collect_dust M e).1,
  (garbage_collect_dust M e).2)` where `setLp L S e = { e with lp_max_abs := L, lp_max_abs_sweep := S }`.
- `FQ2.sweep_done_post`: `CanonInv M Ec → (∃ k, M = 2^k) → M ≤ U16_MAX → Ec.pnl_pos_tot ≤ U128_MAX →
  { Ec with last_full_sweep_completed_slot := now, lp_max_abs := Ec.lp_max_abs_sweep,
  sweep_start_idx := Ec.crank_cursor } = X → (KeeperLocal.garbage_collect_dust M).exec X = (.ok n, E7) →
  E7.lp_max_abs = E7.lp_max_abs_sweep ∧ CanonInv M { E7 with lp_max_abs := Ec.lp_max_abs }`.
- `FQ2.keeper_crank_budget_post`: same hypotheses as `keeper_crank_canon_budget`;
  `OkR (keeper_crank M caller now o rate ap) E (CrankPost M)` where
  `CrankPost M out E' = (out.sweep_complete = false → CanonInv M E') ∧ (out.sweep_complete = true →
  E'.lp_max_abs = E'.lp_max_abs_sweep ∧ CanonInvLpFree M E')` and
  `CanonInvLpFree M e = ∃ L, CanonInv M { e with lp_max_abs := L }` (every clause of `CanonInv`
  except the LP maximum `∀ used LP i, |position i| ≤ lp_max_abs`, the only clause reading
  `lp_max_abs`).
- `FQ2.keeper_crank_canon2`, `FQ2.keeper_crank_post`: the same two conclusions for any `R0` (before
  the accrual) and `R` (after it) with `hR0s`, `hacc`, `hRs`, `hRfee`, `hRP`, `hvisit` (CrankFull5,
  CrankFull8); the budget theorems instantiate them with `StartBudget` and `CrankBudget`.

## Open

- **`CloseSteps M B now o`** (the single remaining hypothesis of `keeper_crank_canon_budget` and
  `keeper_crank_budget_post`), exact statement:
  `∀ idx E, CanonInv M E ∧ CrankBudget M B o E →
  NPS (liquidate_at_oracle M idx now o) E (CanonInv M ∧ CrankBudget M B o) ∧
  NPS (KeeperLocal.touch_account_for_liquidation M idx now o) E (…) ∧
  NPS (KeeperLocal.touch_account_for_force_realize M idx now o) E (…) ∧
  NPS (oracle_close_position_core M idx o) E (…)`.
  Not proven in the time box. What it needs: the mark settlement moves the PnL by at most
  `markGain` and then sets the entry to `o` (so the account's mark term drops to 0); the close
  zeroes the position; the funding part is `fundingPayStep_bound`. `CanonInv` through these calls
  on the `.ok` exits is LEAN-FR's (`LiqHyp`, `CloseRoom`, `LpRoom`); the `Err` exits (the crank
  continues from the state the call left) are not covered there.
- **`SlabInv` / conservation through the crank** (harnesses 145–147): not started.

## Axioms

| Theorem | `#print axioms` |
|---|---|
| `FQ2.BFr.refl`, `FQ2.BFr.trans`, `FQ2.bfr_with_ppt`, `FQ2.bfr_with_ctot`, `FQ2.bfr_with_ins`, `FQ2.OkR_set_bind_P`, `FQ2.acct_setLp`, `FQ2.setAcct_setLp`, `FQ2.set_capital_setLp`, `FQ2.set_pnl_setLp`, `FQ2.ins_setLp`, `FQ2.params_setLp`, `FQ2.fi_setLp` | none |
| `FQ2.bfr_setAcct`, `FQ2.bfr_set_pnl`, `FQ2.bfr_set_capital`, `FQ2.bfr_charge`, `FQ2.okOr_div`, `FQ2.chkI_some`, `FQ2.funding_delta_abs`, `FQ2.cb_same`, `FQ2.crankI_slot`, `FQ2.crankI_acc`, `FQ2.crankI_rate`, `FQ2.startBudget_same0`, `FQ2.crankBudget_sameF`, `FQ2.charge_lp`, `FQ2.snap_lp`, `FQ2.fee_lp`, `FQ2.visit_lp`, `FQ2.scan_lp`, `FQ2.foldl_lp`, `FQ2.gc_lp`, `FQ2.gc_lp_frame`, `FQ2.OkR_tail_post` | propext |
| `FQ2.bfr_modAcc`, `FQ2.bfr_local_set_pnl`, `FQ2.bfr_local_set_capital`, `FQ2.bfr_pay_fee_debt`, `FQ2.bfr_lossPay`, `FQ2.bfr_settleLoss`, `FQ2.bfr_warmupConvert`, `FQ2.acct_modAcc_self'`, `FQ2.acct_modAcc_ne'`, `FQ2.sum_le_mul`, `FQ2.lt_of_budget`, `FQ2.mb_lt`, `FQ2.budget_room`, `FQ2.budget_frame`, `FQ2.acct_local_set_pnl`, `FQ2.acct_local_set_pnl_ne`, `FQ2.fundingPayStep_bound`, `FQ2.budget_of_write`, `FQ2.room_of_budget`, `FQ2.accrue_budget` | propext, Quot.sound |
| `FQ2.budget_fee`, `FQ2.budget_touch`, `FQ2.budget_warmup`, `FQ2.prefix_budget`, `FQ2.crank_visit_budget`, `FQ2.keeper_crank_canon2`, `FQ2.keeper_crank_canon_budget`, `FQ2.gc_pure_canon`, `FQ2.sweep_done_post`, `FQ2.keeper_crank_post`, `FQ2.keeper_crank_budget_post` | propext, Classical.choice, Quot.sound |

No `sorry`, `native_decide`, `bv_decide`, `decide +kernel`. `./scripts/check.sh` passes.

## Differences found between the Rust and the earlier draft or the Kani statements

- `Same` (FQ, the fields `CanonInv` reads) does not include the global funding index, which the
  prologue's accrual moves; a budget on funding reads it. The crank composition is therefore
  restated with one predicate before the accrual and one after it (`keeper_crank_canon2`), with
  `Same0` (also fixing the accrual's inputs) and `SameF` (also fixing the index).
- The funding payment rounds up the amount an account pays and truncates the amount it receives
  (colada.rs:2486–2517); `fundGain` is the rounded-up bound, which covers both.
- Kani's `canonical_inv` (kani.rs:441) has no LP-maximum clause; Lean's `CanonInv` does
  (`AggregatesExact`, Aggregates.lean:113). At sweep completion colada.rs:1875 writes
  `lp_max_abs := lp_max_abs_sweep`; `keeper_crank_budget_post` states the state after it: the
  written value, and every other clause of `CanonInv` (`CanonInvLpFree`). Whether the LP-maximum
  clause holds after completion depends on `lp_max_abs_sweep` bounding every LP position at that
  point, which the input `CanonInv` does not constrain.
- LEAN-FR's `CloseRoom` asks for more room than the `set_pnl` writes of a close need; the budget
  gives `(M + 1) × B ≤ 2^127`, which covers it.
- Harnesses 89 and 97 (`FinalFMb`, `FinalFMc`) cover one-account engines; the theorems here hold
  for every `MAX_ACCOUNTS` (a power of two up to `u16::MAX`) and every state within `StartBudget`.
- The earlier draft (`formal-aristotle2/lemmas/Colada.lean`) states no lemma on the crank; nothing
  to compare.
