# Scope FK: `percolator/tests/kani.rs` harnesses 44, 45, 56, 62, 72 (keeper crank: no panic, frames)

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Lean:

- `ColadaEngine/Percolator/Proofs/CrankNP.lean`: the `NPQ` calculus ("no panic, and a state
  predicate on every outcome"), `Inv M p` (parameters `p`, `RiskEngine.WF M`), the callee step
  lemmas, `crank_visit_NP`.
- `ColadaEngine/Percolator/Proofs/CrankNP2.lean`: loop counters (`Cnt`, `crank_visit_cnt`),
  `crank_loop_NP`, the dust scan `gc_scan_NP` and `gc_NP`.
- `ColadaEngine/Percolator/Proofs/CrankNP3.lean`: `keeper_crank_NP` (the whole crank).
- `ColadaEngine/Percolator/Kani/FinalFK.lean`: `keeper_crank_is_ok` (harnesses 44, 45, 62).
- `ColadaEngine/Percolator/Kani/FinalFKb.lean`: the `sweep_start_idx` frames, `crank_visit_S`.
- `ColadaEngine/Percolator/Kani/FinalFKc.lean`: `crank_loop_out`, `keeper_crank_progress`.
- `ColadaEngine/Percolator/Kani/FinalFKd.lean`: `kani72_crank_bounds` (harness 72, every assertion).

Every theorem is about the executable model the trace replay runs (`keeper_crank`,
`crank_loop`, `crank_visit`, `garbage_collect_dust`, `liquidate_at_oracle`, … in
`Percolator/Crank.lean`, `Liquidation.lean`), for every engine state, every `MAX_ACCOUNTS`
satisfying the compile-time assertion, every slot, oracle and rate. Reused, not restated:
`liquidate_at_oracle_no_panic`, `fee_NP`, `touch_liq_NP`, `close_core_NP`, `pm_*`, `NP_*`
(FinalFBe); `keeper_crank_no_risk_error` (FinalFA3); the `*_WF` lemmas, `crank_visit_WF`, `gc_WF`,
`mask_lt`, `mask_succ`, `usize_as_u16_lt`, `gc_cursor_frame`, `settle_for_crank_cursor`,
`settle_warmup_split`, `liftStep_exec_ok`, `exec_tryR` (Proofs/Keeper.lean); `crank_visit_keeps`
(FinalFCCrank); `OkPost_bind'`, `OkPost_ite'`, `OkPost_strict_chkU`, `keeper_crank_liq_budget`,
`keeper_crank_gc_budget` (Part2Q2b); `keeper_crank_last_cursor`, `keeper_crank_sweep_stamp`
(Part2Q5b).

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `keeper_crank` loop body, one occupied slot (colada.rs:1773–1858) | `crank_visit` (Crank.lean) | `crank_visit_NP` (no panic, `Inv` kept, every outcome); `crank_visit_cnt` (each counter ≤ accounts processed); `crank_visit_S` (never writes `sweep_start_idx`); `crank_visit_sc` (never sets the sweep flag) | proven | 44, 45, 62 (no panic), 72 (frame) |
| `keeper_crank` scanning loop (colada.rs:1765–1876) | `crank_loop` (Crank.lean) | `crank_loop_NP` (no bitmap word or slab entry out of range, no `chkU` counter overflow); `crank_loop_out` (a sweep completes, or the cursor ends on another slot after ≥ 256 scanned slots) | proven | 44, 45, 62, 72 |
| `garbage_collect_dust` (colada.rs:1568) | `garbage_collect_dust`, `gc_scan` (Crank.lean) | `gc_scan_NP`, `gc_NP` | proven | 44, 45, 62 |
| `keeper_crank` (colada.rs:1703) | `keeper_crank` (Crank.lean) | `keeper_crank_NP` (never panics); `keeper_crank_is_ok` (with FA3: always `Ok`); `keeper_crank_progress` (cursor moves or sweep completes; always completes when `MAX_ACCOUNTS ≤ 256`) | proven under the hypotheses listed below | 44, 45, 62, 72 |
| `touch_account_for_force_realize` (colada.rs:1340) | `KeeperLocal.touch_account_for_force_realize` (Liquidation.lean) | `touch_force_NP` | proven | 62 |
| `liquidate_at_oracle` (colada.rs:2242) and callees | Liquidation.lean | `liquidate_S`, `close_core_S`, `slice_core_S`, `charge_fee_S`, `touch_liq_S`, `touch_force_S`, `fee_S` (never write `sweep_start_idx`, every outcome) | proven | 72 |
| `settle_warmup_to_capital` (colada.rs:3490), `accrue_funding`, `set_funding_rate_for_next_interval`, `touch_account`, `settle_mark_to_oracle` | idem | step frames `s_*`, `cur_*`, `pm_accrue`, `pm_rate`, `pm_mark` | proven | 62, 72 |

## Harnesses

| # | Harness | Rust line | Lean theorem | Status | Assumptions dropped | Assumptions kept |
|---|---|---|---|---|---|---|
| 44 | `proof_keeper_crank_advances_slot_monotonically` | kani.rs:2285 | `keeper_crank_is_ok` (FinalFK) with the earlier `keeper_crank_gc_budget`, `keeper_crank_advanced`, `keeper_crank_last_slot`, `keeper_crank_current_slot` | proven for every value (hypotheses below) | the concrete engine (vault 10^5, insurance 10^4, slots 100 → 200, one user with capital 10^4) | `MaxAccountsOk M`; `RiskEngine.WF`; `crank_cursor < MAX_ACCOUNTS` (`RiskEngine::new` sets 0, the crank writes only masked slots, `keeper_crank_cursor`); `liquidation_fee_bps ≤ 10_000` (`sanitize_params`, colada.rs:662); slot `u64`, rate `i64`; valid oracle; the clock does not go back; no stored funding rate; the new rate within the cap |
| 45 | `proof_keeper_crank_best_effort_settle` | kani.rs:2338 | `keeper_crank_is_ok` (FinalFK), `caller_settle_never_fails` (Part1P3b) | proven for every value (as 44) | the undercollateralized caller of the fixture (any caller, any account population) | as 44 |
| 56 | `proof_keeper_crank_charges_elapsed_slots_without_forgiveness` | kani.rs:2699 | `keeper_crank_is_ok` now gives the harness's `is_ok()`; unchanged `kani56_crank_no_forgiveness`, `kani56_charge_exact` (Part2Q4) | partly proven: `is_ok`, no forgiveness, the caller charge; whole-crank insurance delta open | — | — |
| 62 | `proof_keeper_crank_best_effort_liquidation` | kani.rs:3096 | `keeper_crank_is_ok` (FinalFK) = `keeper_crank_no_risk_error` (FA3) + `keeper_crank_NP` (CrankNP3, which uses `liquidate_at_oracle_no_panic`) | proven for every value (as 44) | the single-account engine, deposit 1 000, position 10^7 at 10^6, oracle 10^6, slot 1 | as 44 |
| 72 | `crank_bounds_respected` | kani.rs:3614 | `kani72_crank_bounds` (FinalFKd): `is_ok`, ≤ 120 liquidations, ≤ 32 dust frees, cursor moved or sweep complete, `last_cursor` = stored cursor, sweep complete, completion stamped at `now` | proven for every value (hypotheses below) | one user with capital 10^4, vault 10^4, `0 < now < 10_000`, `MAX_ACCOUNTS = 4` | as 44, plus `sweep_start_idx < MAX_ACCOUNTS` (`RiskEngine::new` sets 0, the crank writes the masked cursor) and, for the non-vacuity assertion only, `MAX_ACCOUNTS ≤ ACCOUNTS_PER_CRANK` (256; the Kani build has 4). The cursor-advance assertion holds for every `MAX_ACCOUNTS` (`keeper_crank_progress`) |

## Open

- **56, whole crank** (unchanged from q4.md): `Δinsurance = fee × dt` over the whole
  `keeper_crank`. Needs (a) an insurance frame for a visit of a flat account whose fee is already
  charged at `now` (fee step with `dt = 0`, funding, warmup with no fee debt, no liquidation or
  force-realize close), (b) the loop invariant "only the caller's slot is used" (a `used` frame
  through `crank_visit`, the same walk as `crank_visit_S`), (c) the dust scan's fee step with
  `dt = 0`. Not proven in this round (see lane result).

## Axioms (`#print axioms`)

| Theorem | Axioms |
|---|---|
| `crank_visit_NP`, `crank_visit_cnt`, `crank_loop_NP`, `gc_scan_NP`, `gc_NP`, `keeper_crank_NP` | propext, Classical.choice, Quot.sound |
| `touch_force_NP` | propext |
| `keeper_crank_is_ok`, `crank_loop_out`, `keeper_crank_progress`, `kani72_crank_bounds` | propext, Classical.choice, Quot.sound |
| `liquidate_S`, `crank_visit_S`, `crank_visit_sc` | propext, Quot.sound |

No `bv_decide`, no `native_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- Harness 72's cursor-advance assertion (`crank_cursor != cursor_before || sweep_complete`)
  depends on `sweep_start_idx` being a slot of the slab; the harness gets it from
  `RiskEngine::new`. Its non-vacuity assertion (`sweep_complete`) holds because the Kani build's
  slab (4 slots) is at most `ACCOUNTS_PER_CRANK`; on a larger slab a single crank need not
  complete a sweep, only advance the cursor.
- The no-panic half needs `crank_cursor < MAX_ACCOUNTS`: the loop reads `self.used[idx >> 6]` and
  `self.accounts[idx]` from the stored cursor before masking it. `RiskEngine::new` and every
  crank keep it a slot, so the precondition is an engine invariant, not a restriction.
