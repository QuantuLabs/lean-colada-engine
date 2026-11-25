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
  fee, and the whole `keeper_crank`. Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon3`.
- `CrankCanon4.lean` — imports `CrankCanon3`; the room predicate `CrankRoom` and its discharge.
  Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon4`.
- `CrankCanon5.lean` — imports `CrankCanon4`; non-panic postconditions (`NPS`), the visit's
  best-effort fee, and one `crank_visit` from its step contracts. Build:
  `lake build ColadaEngine.Percolator.Proofs.CrankCanon5`.
- `CrankCanon6.lean` — imports `CrankCanon5`; `keeper_crank` from the step contracts of a visit.
  Build: `lake build ColadaEngine.Percolator.Proofs.CrankCanon6`.

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `keeper_crank` sweep loop (colada.rs:1765–1876) | `crank_loop` (Crank.lean) | `FQ.crank_loop_keeps` | proven for every value (any invariant a visit keeps; any budget, cursor, state) | toward 89, 97 |
| `garbage_collect_dust` (colada.rs:1568), as the crank runs it | `KeeperLocal.garbage_collect_dust`, `KeeperLocal.gc_scan` (Crank.lean) | `FQ.gc_scan_ok_eq`, `FQ.gc_ok_eq` (equal to the pure `garbage_collect_dust`, `gc_scan` of Fees.lean on every successful run), `FQ.gcFr_gc`, `FQ.gc_canon` | proven for every value | GC step of 89, 95, 97 (70 is already proven on the pure model) |
| `set_current_slot_monotonic` (colada.rs:1716), `accrue_funding` (2397), `set_funding_rate_for_next_interval` (2457), sweep start (1719–1725), `last_crank_slot` (1741) | `set_current_slot_monotonic`, `accrue_funding`, `set_funding_rate_for_next_interval` (Funding.lean) | `FQ.slot_eq`, `FQ.accrue_same`, `FQ.rate_same`, `FQ.canon_same` | proven for every value | prologue of 89, 97 (funding rate input of 97) |
| caller's `settle_maintenance_fee_best_effort_for_crank` (colada.rs:1745, 1257) | `fee_best_effortM` under `tryR` | `FQ.fee_tryR_cases`, `FQ.fee_canon`, `FQ.crankRoom_fee` | proven for every value | caller step of 89 / 56 |
| `keeper_crank` (colada.rs:1703) | `keeper_crank` (Crank.lean) | `FQ.keeper_crank_canon`, `FQ.keeper_crank_canon_room`, `FQ.keeper_crank_canon_steps` | proven under stated hypotheses (the step contracts of a visit; sweep not completing in this call) | 89, 97 (and the crank step of 95, 118, 146, 147) toward every value |
| visit's `settle_maintenance_fee_best_effort_for_crank` (colada.rs:1783, 1257) | `fee_best_effortM` under `tryR` | `FQ.NPS_fee`, `FQ.fee_used` | proven for every value (every non-panic exit keeps `CanonInv ∧ CrankRoom`) | visit step of 89 |
| `crank_visit` (colada.rs:1773–1858) | `crank_visit` (Crank.lean) | `FQ.crank_visit_VI` | proven under stated hypotheses (contracts of the settlement prefix, the liquidation and the closes) | 86 / 89 (liquidation inside the visit) |
| `touch_account` (colada.rs:2523) + `settle_warmup_to_capital_for_crank` (1310) inside the visit | `touch_account`, `KeeperLocal.settle_warmup_to_capital_for_crank` | — (hypothesis `hpre`) | open | 89 |
| `liquidate_at_oracle` (colada.rs:2242), `touch_account_for_liquidation`, `touch_account_for_force_realize`, `oracle_close_position_core` inside the visit | Liquidation.lean, Crank.lean | — (hypotheses `hliq`, `htl`, `htf`, `hclose`) | open (LEAN-FR lane for the liquidation) | 86, 89, 146, 147 |

## Hypotheses (each stated once)

| Name | Statement | Where |
|---|---|---|
| `CrankRoom M e` (CrankCanon4) | `FS.PnlPosRoom e ∧ ∀ i, is_used M e i → (acct e i).reserved_pnl = 0` | The no-saturation and reserve predicate. `PnlPosRoom` (`pnl_pos_tot ≤ 2^127`) makes `set_pnl`'s saturating add before its subtraction exact (colada.rs:894–898); the zero reserve discharges `FS.ReserveOk` for every settled PnL (only `set_reserved_pnl`, colada.rs:1407, writes a nonzero reserve; the crank never calls it). |
| `hpow`, `hM16` | `∃ k, M = 2^k`, `M ≤ u16::MAX` | `MAX_ACCOUNTS` compile-time assertion (colada.rs:41); slots are `u16`. |
| `hvisit` | every successful `crank_visit M idx now o fra s` from `CanonInv ∧ R` ends in `CanonInv ∧ R` | the per-visit contract; it consumes the liquidation's own theorem (`liquidate_at_oracle` keeps `CanonInv` on every non-panic exit, since the visit continues after an `Err`) and the room for each PnL the visit writes. |
| `out.sweep_complete = false` | the sweep does not complete in this call | required: see Open (LP maximum at sweep completion). |
| `VI M e` (CrankCanon5) | `CanonInv M e ∧ CrankRoom M e` | the invariant a visit carries. |
| `hpre` | `∀ idx E1 E2, VI M E1 → (E2 = E1 ∨ touch_account M E1 idx = .ok E2) → VI M (settle_warmup_to_capital_for_crank M E2 idx)` | the visit's settlement prefix (funding, then warmup; colada.rs:1785–1786). |
| `hliq`, `htl`, `htf`, `hclose` | `∀ idx E, VI M E → NPS (step) E (VI M)`, `NPS m E Q` = every exit of `m` from `E` that is not a panic ends in a state satisfying `Q` | the liquidation and the dust/force-realize closes: the visit continues after an `Err` from the state the call left, so the contract covers `Err` exits, not only `Ok`. |

Which steps preserve `CrankRoom` and which need it assumed: the prologue (`crankRoom_same`: it
reads only accounts, bitmap and `pnl_pos_tot`, none of which the prologue writes), the caller's fee
(`crankRoom_fee`) and the cursor write preserve it; the dust collection needs only
`pnl_pos_tot ≤ u128::MAX` (`crankRoom_P`); a visit's funding and mark writes can raise
`pnl_pos_tot` by up to `2^127` per account, so `PnlPosRoom` after them is part of the visit
contract (it is not implied by `CrankRoom` before the visit when other accounts hold positive PnL).

## Statements

- `FQ.crank_loop_keeps`: `(∀ idx s E, I E → OkS (crank_visit M idx now o fra s) E I) →
  ∀ fuel s E, I E → OkS (crank_loop M now o fra fuel s) E I`, where `OkS m E Q` says every
  successful run of `m` from `E` ends in a state satisfying `Q`.
- `FQ.gc_scan_ok_eq`: `OkR (KeeperLocal.gc_scan M start offs acc) E (fun q E' =>
  gc_scan M start offs E acc = (E', q))`; `FQ.gc_ok_eq`: likewise for `garbage_collect_dust`.
- `FQ.gc_canon`: `CanonInv M E → (∃ k, M = 2^k) → M ≤ U16_MAX → E.pnl_pos_tot ≤ U128_MAX →
  OkS (KeeperLocal.garbage_collect_dust M) E (CanonInv M)`.
- `FQ.keeper_crank_canon`: for `R` with `hRs : R e → Same e e' → R e'`,
  `hRfee` (the caller's fee keeps `R`), `hRP : R e → e.pnl_pos_tot ≤ U128_MAX` and `hvisit`:
  `CanonInv M E → R E → OkR (keeper_crank M caller now o rate ap) E
  (fun out E' => out.sweep_complete = false → CanonInv M E')`.
- `FQ.keeper_crank_canon_room`: the same with `R := CrankRoom M`, all of `R`'s obligations
  discharged: `CanonInv M E → CrankRoom M E → (keeper_crank …).exec E = (.ok out, E') →
  out.sweep_complete = false → CanonInv M E'` (given `hvisit` for `CanonInv ∧ CrankRoom`).
- `FQ.NPS_fee`: `VI M E → NPS (fee_best_effortM M i now) E (VI M)`.
- `FQ.crank_visit_VI`: `hpre → hliq → htl → htf → hclose → VI M E →
  OkS (crank_visit M idx now o fra s) E (VI M)`, for every `fra`, loop state and slot.
- `FQ.keeper_crank_canon_steps`: `(∃ k, M = 2^k) → M ≤ U16_MAX → (hpre, hliq, htl, htf, hclose for
  every slot) → CanonInv M E → CrankRoom M E → (keeper_crank M caller now o rate ap).exec E =
  (.ok out, E') → out.sweep_complete = false → CanonInv M E'`.

## Open

- **The step contracts of a visit.** `crank_visit` itself is composed (`FQ.crank_visit_VI`); what
  remains are the per-step contracts it takes. (a) `hliq`: the liquidation (`liquidate_at_oracle`)
  on every non-panic exit — the crank continues after an `Err` from the state the call left
  (LEAN-FR's lane states the `.ok` case); (b) `htl`, `htf`, `hclose`: the dust/force closes on every
  non-panic exit; (c) `hpre`: funding then warmup. For (c) the pieces exist for the trading model's
  `settle_warmup_to_capital` (`FS.touch_account_canonBut`, `FS.keeper_touch_account_canon`,
  `FS.settle_warmup_loss_canon`, `Q6.settle_warmup_positive_canon`, `TradeInv.ppt_le_of_slot`); the
  crank runs the keeper copy (`KeeperLocal.settle_warmup_to_capital`, `Warmup.lean`), and the
  equality of the two copies is not proven here. The room it needs: `PnlPosRoom` after the funding
  write and a funding result other than `i128::MIN`.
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
| `FQ.crank_loop_keeps` | propext, Quot.sound |
| `FQ.gc_scan_ok_eq`, `FQ.gc_ok_eq`, `FQ.gc_canon` | propext, Classical.choice, Quot.sound |
| `FQ.canon_same`, `FQ.fee_tryR_cases`, `FQ.crankRoom_same` | propext |
| `FQ.accrue_same` | none |
| `FQ.fee_canon`, `FQ.crankRoom_fee` | propext, Classical.choice, Quot.sound |
| `FQ.crankRoom_P` | propext, Quot.sound |
| `FQ.keeper_crank_canon`, `FQ.keeper_crank_canon_room` | propext, Classical.choice, Quot.sound |
| `FQ.crank_visit_VI`, `FQ.NPS_fee`, `FQ.keeper_crank_canon_steps` | propext, Classical.choice, Quot.sound |
| `FQ.fee_used`, `FQ.VI_counter`, `FQ.VI_sweepmax`, `FQ.VI_same`, `FQ.OkS_tryR_bind` | propext |
| `FQ.NPS_liftStep`, `FQ.OkS_strict_bind` | none |

No `sorry`, `native_decide`, `bv_decide`, `decide +kernel`.

## Differences found between the Rust and the earlier draft or the Kani statements

- Kani's `canonical_inv` (kani.rs:441) has no LP-maximum clause; Lean's `CanonInv` does
  (`AggregatesExact`, Aggregates.lean:113). Through `keeper_crank` the clause is carried while the
  sweep is in progress; at sweep completion it depends on the sweep accumulator (colada.rs:1875),
  so the general crank theorem is stated for a sweep that does not complete in the call.
- Harnesses 89 and 97 (`FinalFMb`, `FinalFMc`) cover one-account engines; the crank theorem here
  holds for every `MAX_ACCOUNTS` and state, with the per-visit contract and the room predicate as
  the stated hypotheses.
- The crank runs a monadic copy of the dust collection (`KeeperLocal.gc_scan`, which panics on an
  out-of-range bitmap or slab read) while the GC proofs of `Accounts.lean` are about the pure
  `gc_scan`; `FQ.gc_scan_ok_eq` proves them equal on every successful run, so those proofs apply to
  the crank.
- The earlier draft (`formal-aristotle2/lemmas/Colada.lean`) states no lemma on the crank; nothing
  to compare.
