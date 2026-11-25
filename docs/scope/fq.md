# Scope FQ: `keeper_crank` keeps the canonical invariant, for every state

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Continues
`docs/scope/fm.md` (crank harnesses within their bounds), `fs.md` (settlement steps), `fk.md`
(crank frames). `CanonInv` is Q3's restatement of Kani's `canonical_inv` (`Part2Q3.lean`). Lean
files (imported by `ColadaEngine.lean`), namespace `ColadaEngine.Percolator.FQ`:

- `ColadaEngine/Percolator/Proofs/CrankCanon.lean` — imports `Proofs/CrankInv2`; success-only
  postconditions (`OkS`) and the sweep loop. Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon`.
- `CrankCanon2.lean` — imports `CrankCanon`; the crank's monadic dust collection equals the pure
  one on success, and keeps `CanonInv`. Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon2`.
- `CrankCanon3.lean` — imports `CrankCanon2`, `Kani/FinalFMd`; the prologue frames, the caller's
  fee, and `keeper_crank` from a visit contract. Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon3`.
- `CrankCanon4.lean` — imports `CrankCanon3`; the room predicate `CrankRoom` and what keeps it.
  Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon4`.
- `CrankCanon5.lean` — imports `CrankCanon4`; non-panic postconditions (`NPS`), the visit's
  best-effort fee, and one `crank_visit` from its step contracts. Build:
  `lake build ColadaEngine.Percolator.Proofs.CrankCanon5`.
- `CrankCanon6.lean` — imports `CrankCanon5`; `keeper_crank` from the step contracts of a visit.
  Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon6`.
- `CrankCanon7.lean` — imports `CrankCanon6`; the crank's copy of `settle_warmup_to_capital`
  equals the trading model's. Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon7`.
- `CrankCanon8.lean` — imports `CrankCanon7`, `Proofs/TradeInvAfter`; the visit's funding and
  warmup steps keep `CanonInv ∧ CrankRoom` at a state with room. Build:
  `lake build ColadaEngine.Percolator.Proofs.CrankCanon8`.

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `keeper_crank` sweep loop (colada.rs:1765–1876) | `crank_loop` (Crank.lean) | `FQ.crank_loop_keeps` | proven for every value (any invariant a visit keeps; any budget, cursor, state) | toward 89, 97 |
| `garbage_collect_dust` (colada.rs:1568), as the crank runs it | `KeeperLocal.garbage_collect_dust`, `KeeperLocal.gc_scan` (Crank.lean) | `FQ.gc_scan_ok_eq`, `FQ.gc_ok_eq` (equal to the pure `garbage_collect_dust`, `gc_scan` of Fees.lean on every successful run), `FQ.gcFr_gc`, `FQ.gc_canon` | proven for every value | GC step of 89, 95, 97 (70 is already proven on the pure model) |
| `set_current_slot_monotonic` (colada.rs:1716), `accrue_funding` (2397), `set_funding_rate_for_next_interval` (2457), sweep start (1719–1725), `last_crank_slot` (1741) | `set_current_slot_monotonic`, `accrue_funding`, `set_funding_rate_for_next_interval` (Funding.lean) | `FQ.slot_eq`, `FQ.accrue_same`, `FQ.rate_same`, `FQ.canon_same` | proven for every value | prologue of 89, 97 (funding rate input of 97) |
| caller's `settle_maintenance_fee_best_effort_for_crank` (colada.rs:1745, 1257) | `fee_best_effortM` under `tryR` | `FQ.fee_tryR_cases`, `FQ.fee_canon`, `FQ.crankRoom_fee` | proven for every value | caller step of 89 / 56 |
| visit's `settle_maintenance_fee_best_effort_for_crank` (colada.rs:1783, 1257) | `fee_best_effortM` under `tryR` | `FQ.NPS_fee`, `FQ.NPS_fee_R`, `FQ.fee_used` | proven for every value (every non-panic exit keeps `CanonInv ∧ R` for every `R` the fee keeps; `CrankRoom` is one) | visit step of 89 |
| `touch_account` (colada.rs:2523) inside the visit (1785) | `touch_account` (Funding.lean) | `FQ.touch_VI`, `FQ.touch_keeps` | proven for every state with room (`pnl_pos_tot ≤ 2^127` after the write, result not `i128::MIN`) | 89 |
| `settle_warmup_to_capital_for_crank` (colada.rs:1310, 1786), `settle_warmup_to_capital` (3490) | `KeeperLocal.settle_warmup_to_capital_for_crank`, `KeeperLocal.settle_warmup_to_capital` (Warmup.lean) | `FQ.warmLoss_eq_core`, `FQ.warmProfit_eq_core`, `FQ.keeper_settle_warmup_eq` (the crank's copy equals the trading model's), `FQ.warmup_VI`, `FQ.room_of_keeps` | proven for every state whose account PnL is an `i128` below `2^127` | 89, 147 (warmup step) |
| visit prefix: funding then warmup (colada.rs:1785–1786) | — | `FQ.prefix_VI` | proven for every state with `VisitRoom` at the visited slot | 89 |
| `crank_visit` (colada.rs:1773–1858) | `crank_visit` (Crank.lean) | `FQ.crank_visit_keeps` | proven for every invariant its steps keep | 86 / 89 |
| `keeper_crank` (colada.rs:1703) | `keeper_crank` (Crank.lean) | `FQ.keeper_crank_canon` (from a visit contract), `FQ.keeper_crank_canon_steps` (from the step contracts) | proven for every invariant `R` the visit's steps keep, for a sweep not completing in the call; an `R` the PnL-writing steps keep from every state is open | 89, 97 (and the crank step of 95, 118, 146, 147) toward every value |
| `liquidate_at_oracle` (colada.rs:2242), `touch_account_for_liquidation`, `touch_account_for_force_realize`, `oracle_close_position_core` inside the visit | Liquidation.lean, Crank.lean | — (hypotheses `hliq`, `htl`, `htf`, `hclose`) | open (LEAN-FR lane for the liquidation) | 86, 89, 146, 147 |

## Hypotheses (each stated once)

| Name | Statement | Where |
|---|---|---|
| `CrankRoom M e` (CrankCanon4) | `FS.PnlPosRoom e ∧ ∀ i, is_used M e i → (acct e i).reserved_pnl = 0` | The no-saturation and reserve predicate. `PnlPosRoom` (`pnl_pos_tot ≤ 2^127`) makes `set_pnl`'s saturating add before its subtraction exact (colada.rs:894–898); the zero reserve discharges `FS.ReserveOk` for every settled PnL (only `set_reserved_pnl`, colada.rs:1407, writes a nonzero reserve; the crank never calls it). |
| `VI M e` (CrankCanon5) | `CanonInv M e ∧ CrankRoom M e` | the state a visit's steps start from. |
| `VisitRoom M idx E1` (CrankCanon8) | `(I128_MIN ≤ pnl ∧ pnl < 2^127)` for slot `idx` of `E1` `∧ ∀ E2, touch_account M E1 idx = .ok E2 → PnlPosRoom E2 ∧ (acct E2 idx).pnl ≠ I128_MIN` | the room the visit's funding write needs: the account's PnL is an `i128` (`RiskEngine.WF`), and the funding result neither overflows `pnl_pos_tot`'s room nor is `i128::MIN`. |
| `hpow`, `hM16` | `∃ k, M = 2^k`, `M ≤ u16::MAX` | `MAX_ACCOUNTS` compile-time assertion (colada.rs:41); slots are `u16`. |
| `R`, `hRs`, `hRfee`, `hRP` | an invariant `R` unchanged when no field `CanonInv` reads changes (`Same`), kept by the maintenance fee, bounding `pnl_pos_tot` by `u128::MAX` | the invariant the crank carries besides `CanonInv`; `CrankRoom` satisfies all three (`crankRoom_same`, `crankRoom_fee`, `crankRoom_P`). |
| `hpre`, `hliq`, `htl`, `htf`, `hclose` | the visit's settlement prefix, liquidation and closes keep `CanonInv ∧ R` (the last four on every exit that is not a panic: `NPS`) | the visit continues after an `Err` from the state the call left, so these contracts cover `Err` exits, not only `Ok`. |
| `out.sweep_complete = false` | the sweep does not complete in this call | required: see Open (LP maximum at sweep completion). |

Which steps keep `CrankRoom` and which need room assumed: the prologue (`crankRoom_same`), the
caller's and the visit's maintenance fee (`crankRoom_fee`, `NPS_fee`), the cursor write, the
counters and the LP sweep maximum keep it for every state. Funding then warmup keep it at a state
with `VisitRoom` (`prefix_VI`): warmup never raises `pnl_pos_tot` nor moves a reserve
(`warmup_VI`), but the funding write can raise `pnl_pos_tot` by up to `2^127`, so `PnlPosRoom` after
it is assumed (`VisitRoom`). The dust collection needs only `pnl_pos_tot ≤ u128::MAX`
(`crankRoom_P`). Because funding (and the liquidation's mark) can take a state satisfying
`CanonInv ∧ CrankRoom` to one with `pnl_pos_tot > 2^127` when other accounts hold positive PnL,
`CrankRoom` alone is not kept by every visit from every state; the crank theorems are therefore
stated for any invariant `R` the steps keep, and `CrankRoom` is not plugged in as that `R`.

## Statements

- `FQ.crank_loop_keeps`: `(∀ idx s E, I E → OkS (crank_visit M idx now o fra s) E I) →
  ∀ fuel s E, I E → OkS (crank_loop M now o fra fuel s) E I`, where `OkS m E Q` says every
  successful run of `m` from `E` ends in a state satisfying `Q`.
- `FQ.gc_scan_ok_eq`: `OkR (KeeperLocal.gc_scan M start offs acc) E (fun q E' =>
  gc_scan M start offs E acc = (E', q))`; `FQ.gc_ok_eq`: likewise for `garbage_collect_dust`.
- `FQ.gc_canon`: `CanonInv M E → (∃ k, M = 2^k) → M ≤ U16_MAX → E.pnl_pos_tot ≤ U128_MAX →
  OkS (KeeperLocal.garbage_collect_dust M) E (CanonInv M)`.
- `FQ.keeper_crank_canon`: for `R` with `hRs`, `hRfee`, `hRP` and `hvisit : ∀ fra idx s e,
  CanonInv M e → R e → OkS (crank_visit M idx now o fra s) e (CanonInv M ∧ R)`:
  `CanonInv M E → R E → OkR (keeper_crank M caller now o rate ap) E
  (fun out E' => out.sweep_complete = false → CanonInv M E')`.
- `FQ.NPS_fee`: `VI M E → NPS (fee_best_effortM M i now) E (VI M)`; `FQ.NPS_fee_R`: the same for
  `CanonInv ∧ R`, any `R` the fee keeps.
- `FQ.crank_visit_keeps`: for every `J` with `hfee`, `hcnt`, `hswm` (the fee keeps `J`; `J` ignores
  the lifetime close counter and the LP sweep maximum), `hpre`, `hliq`, `htl`, `htf`, `hclose`:
  `J E → OkS (crank_visit M idx now o fra s) E J`.
- `FQ.keeper_crank_canon_steps`: `(∃ k, M = 2^k) → M ≤ U16_MAX → hRs → hRfee → hRP → (hpre, hliq,
  htl, htf, hclose for every slot, on `CrankI M R = CanonInv ∧ R`) → CanonInv M E → R E →
  (keeper_crank M caller now o rate ap).exec E = (.ok out, E') → out.sweep_complete = false →
  CanonInv M E'`.
- `FQ.keeper_settle_warmup_eq`: `idx < E.accounts.size → I128_MIN ≤ pnl → pnl < 2^127 →
  KeeperLocal.settle_warmup_to_capital M E idx = settle_warmup_to_capital M E idx`.
- `FQ.touch_VI`: `VI M E1 → touch_account M E1 idx = .ok E2 → PnlPosRoom E2 →
  (acct E2 idx).pnl ≠ I128_MIN → VI M E2`.
- `FQ.warmup_VI`: `VI M E → (is_used M E idx → I128_MIN ≤ pnl ∧ pnl < 2^127) →
  VI M (KeeperLocal.settle_warmup_to_capital_for_crank M E idx)`.
- `FQ.prefix_VI`: `VI M E1 → (is_used M E1 idx → VisitRoom M idx E1) →
  (E2 = E1 ∨ touch_account M E1 idx = .ok E2) →
  VI M (KeeperLocal.settle_warmup_to_capital_for_crank M E2 idx)`.

## Open

- **An invariant the PnL-writing steps keep from every state.** `CrankRoom` is kept by every step
  except those that write PnL (funding, the liquidation's mark, the closes), which keep it only
  with room after the write (`VisitRoom` for funding). An end-to-end crank theorem needs an `R`
  for `keeper_crank_canon_steps` that these steps keep from every `CanonInv ∧ R` state — e.g. a
  PnL budget: `pnl_pos_tot` plus the positive PnL the visits still to run can add stays below
  `2^127` — and a lemma discharging it from caller-checkable bounds (positions, funding index
  change since each account's snapshot, oracle move). Not done in the time box.
- **The liquidation and close contracts** `hliq`, `htl`, `htf`, `hclose`: every non-panic exit,
  since the crank continues after an `Err` from the state the call left (LEAN-FR's lane states the
  `.ok` case of the liquidation).
- **Sweep completion** (`out.sweep_complete = true`): at completion `lp_max_abs` takes the value
  of the sweep accumulator `lp_max_abs_sweep` (colada.rs:1875), which the crank's visits feed
  (1852–1855). The LP-maximum clause of `CanonInv` (`∀ LP i, |position i| ≤ lp_max_abs`, a clause
  Kani's `canonical_inv` does not have) then holds when the accumulator bounds every LP position;
  `CanonInv` on the input says nothing of `lp_max_abs_sweep`, so the theorem is stated for a sweep
  that does not complete in the call. Stating the completing case needs an invariant on the
  accumulator across cranks (the slots already swept in the current sweep).

## Axioms

| Theorem | `#print axioms` |
|---|---|
| `FQ.crank_loop_keeps`, `FQ.crank_visit_keeps`, `FQ.warmLoss_eq_core` | propext, Quot.sound |
| `FQ.gc_scan_ok_eq`, `FQ.gc_ok_eq`, `FQ.gc_canon` | propext, Classical.choice, Quot.sound |
| `FQ.canon_same`, `FQ.fee_tryR_cases`, `FQ.crankRoom_same` | propext |
| `FQ.accrue_same` | none |
| `FQ.fee_canon`, `FQ.crankRoom_fee` | propext, Classical.choice, Quot.sound |
| `FQ.crankRoom_P` | propext, Quot.sound |
| `FQ.keeper_crank_canon`, `FQ.keeper_crank_canon_steps` | propext, Classical.choice, Quot.sound |
| `FQ.NPS_fee`, `FQ.NPS_fee_R` | propext, Classical.choice, Quot.sound |
| `FQ.warmProfit_eq_core`, `FQ.keeper_settle_warmup_eq` | propext, Classical.choice, Quot.sound |
| `FQ.touch_keeps`, `FQ.touch_VI`, `FQ.warmup_VI`, `FQ.prefix_VI` | propext, Classical.choice, Quot.sound |
| `FQ.fee_used`, `FQ.VI_counter`, `FQ.VI_sweepmax`, `FQ.VI_same`, `FQ.OkS_tryR_bind`, `FQ.room_of_keeps` | propext |
| `FQ.NPS_liftStep`, `FQ.OkS_strict_bind` | none |

No `sorry`, `native_decide`, `bv_decide`, `decide +kernel`.

## Differences found between the Rust and the earlier draft or the Kani statements

- Kani's `canonical_inv` (kani.rs:441) has no LP-maximum clause; Lean's `CanonInv` does
  (`AggregatesExact`, Aggregates.lean:113). Through `keeper_crank` the clause is carried while the
  sweep is in progress; at sweep completion it depends on the sweep accumulator (colada.rs:1875),
  so the general crank theorem is stated for a sweep that does not complete in the call.
- Harnesses 89 and 97 (`FinalFMb`, `FinalFMc`) cover one-account engines; the crank theorems here
  hold for every `MAX_ACCOUNTS` and state, with an invariant `R` the visit's steps keep and the
  step contracts as the stated hypotheses.
- The crank runs its own copy of `settle_warmup_to_capital` (`Warmup.lean`, `KeeperLocal`); the
  trading proofs are about `Trading.lean`'s. `FQ.keeper_settle_warmup_eq` proves them equal when the
  account's PnL is an `i128` below `2^127` (the copies write `pnl - x` and `pnl - (x as i128)`).
- The crank runs a monadic copy of the dust collection (`KeeperLocal.gc_scan`, which panics on an
  out-of-range bitmap or slab read) while the GC proofs of `Accounts.lean` are about the pure
  `gc_scan`; `FQ.gc_scan_ok_eq` proves them equal on every successful run, so those proofs apply to
  the crank.
- The earlier draft (`formal-aristotle2/lemmas/Colada.lean`) states no lemma on the crank; nothing
  to compare.
