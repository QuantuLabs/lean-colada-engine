# Scope H — keeper crank, liquidation, warmup, funding

Rust: `percolator/src/colada.rs` lines 1649–2675 (crate commit 5a45cbd).
Lean: `ColadaEngine/Percolator/{Warmup,Funding,Liquidation,Crank}.lean`, proofs in
`ColadaEngine/Percolator/Proofs/Keeper.lean`.

## Model conventions

- `&mut self` methods run in `EngM := ExceptT Fault (StateM RiskEngine)`: when the Rust returns
  `Err` after writing state, the model keeps those writes, because `keeper_crank` swallows many
  errors (`let _ =`, `match … Err(_) =>`) and continues from that state. `EngM.toplevel` gives the
  runtime view (any fault rolls the instruction back).
- `Fault.panic` models a Rust panic (out-of-bounds index, plain `+` overflowing with
  `overflow-checks = true`); `let _ =` cannot swallow it.
- Methods that fail only before writing are pure functions `RiskEngine → Result RiskEngine` and
  are lifted with `liftStep`.
- `MAX_ACCOUNTS` is the explicit argument `M`.

## Coverage (generated with `grep -nE "fn |const |struct |enum |trait "` over 1649–2675)

| Rust item (colada.rs) | Lean | Notes |
|---|---|---|
| `require_fresh_crank` :1654 | `require_fresh_crank` (Crank) | |
| `require_recent_full_sweep` :1665 | `require_recent_full_sweep` (Crank) | |
| `force_realize_active` :1676 | `force_realize_active` (Crank) | |
| `keeper_crank` :1703 | `keeper_crank`, loop `crank_loop`, body `crank_visit`, loop state `CrankLoop` (Crank) | `_allow_panic` unused, as in Rust |
| `mark_pnl_for_position` :1910 | `mark_pnl_for_position` (Liquidation) | |
| `compute_liquidation_close_amount` :1946 | `compute_liquidation_close_amount` (Liquidation) | |
| `liquidation_fee_for_abs` :2002 | `liquidation_fee_for_abs` (Liquidation) | `none` = panic of `+ 9999` |
| `charge_liquidation_fee_delta` :2011 | `charge_liquidation_fee_delta` (Liquidation) | `&mut u128` → returned |
| `oracle_close_position_slice_core` :2056 | `oracle_close_position_slice_core` (Liquidation) | |
| `oracle_close_position_core` :2162 | `oracle_close_position_core` (Liquidation) | |
| `liquidate_at_oracle` :2242 | `liquidate_at_oracle` (Liquidation) | |
| `withdrawable_pnl` :2328 | `withdrawable_pnl` (Warmup) | |
| `update_warmup_slope` :2354 | `update_warmup_slope` (Warmup) | `debug_assert!` :2373 is `cfg(any(test, kani))`, always true, not modelled |
| `accrue_funding` :2400 | `accrue_funding`, `funding_delta`, `FUNDING_MAX_DT` (Funding) | |
| `set_funding_rate_for_next_interval` :2457 | `set_funding_rate_for_next_interval` (Funding) | |
| `accrue_funding_with_rate` :2467 | `accrue_funding_with_rate` (Funding) | returns the state at the error |
| `settle_account_funding` :2479 | `settle_account_funding`, `funding_payment` (Funding) | |
| `touch_account` :2523 | `touch_account` (Funding) | |
| `settle_mark_to_oracle` :2539 | `settle_mark_to_oracle` (Liquidation) | |
| `settle_mark_to_oracle_best_effort` :2574 | `settle_mark_to_oracle_best_effort` (Liquidation) | |
| `touch_account_full` :2604 | `touch_account_full` (Liquidation) | |
| `touch_account_for_crank` :2659 | `touch_account_for_crank` (Liquidation) | never called in the crate |

No `const`, `struct`, `enum` or `trait` is declared in the range (the types and constants it
uses are in `Types.lean`).

### Local copies (outside the range, called by it; `namespace ColadaEngine.Percolator.Local`)

| Rust (colada.rs) | Lean (file) |
|---|---|
| `effective_max_funding_rate_bps_per_slot` :685, `validate_funding_rate` :693, `set_current_slot_monotonic` :711, `warmup_cap_for` :720 | Warmup |
| `is_used` :836, `clear_used` :850, `set_pnl` :894, `set_capital` :909, `haircut_ratio` :938, `signed_residual` :953, `effective_pos_pnl` :971 | Warmup |
| `pay_fee_debt_from_capital` :1319, `settle_warmup_to_capital` :3490 | Warmup |
| `settle_maintenance_fee` :1190, `settle_maintenance_fee_best_effort_for_crank` :1257 (common body `charge_maintenance`), `avail_gross_of` :1356 | Liquidation |
| `account_equity_mtm_at_oracle` :2892 (`payDebt` = its inner loop), `is_above_margin_bps_mtm` :2924, `is_above_maintenance_margin_mtm` :2941 | Liquidation |
| `touch_account_for_force_realize` :1340, `touch_account_for_liquidation` :1362 | Liquidation (top level, not in `Local`, since they are built from this range's functions) |
| `settle_warmup_to_capital_for_crank` :1310, `free_slot` :1546, `garbage_collect_dust` :1568 (`gc_scan`, `isDust`), `usedWord`/`accountAt` (panicking indexers) | Crank |

## Theorems

| Rust function | Lean specification | Theorem | Status | Kani harness it settles |
|---|---|---|---|---|
| `mark_pnl_for_position` :1910 | `mark_pnl_for_position` | `mark_pnl_exact`: `= trunc((oracle−entry)·pos / 10^6)`, `Overflow` iff the `i128` product overflows | proven | — (no harness; Kani only bounded it) |
| same | same | `mark_pnl_long_short_sum`: equal long and short marks sum to 0 | proven | — |
| `settle_account_funding` :2479 | `funding_payment` | `funding_payment_bounds`: payment = `⌈p·ΔF/10^6⌉` | proven | `funding_p3_bounded_drift_between_opposite_positions` (all widths; drift ≤ 1, not 2) |
| same | same | `funding_pair_sum`, `funding_list_sum`, `funding_zero_sum`: netted positions pay `[0, 0.999999·n]` together | proven | `funding_p3_…` generalised to n accounts |
| `touch_account` :2523 | `touch_account` | `touch_account_idempotent` | proven | `funding_p1_settlement_idempotent` (unbounded) |
| `accrue_funding` :2400 | `accrue_funding` | `accrue_funding_sets_last_slot`, `accrue_funding_twice` (same slot ⇒ no-op) | proven | — |
| `withdrawable_pnl` :2328 | `withdrawable_pnl` | `withdrawable_pnl_mono` (monotone in the clock) | proven | `i5_warmup_monotonicity` (unbounded) |
| same | same | `withdrawable_pnl_le_pos` (≤ positive PnL) | proven | `i5_warmup_bounded_by_pnl` (unbounded) |
| `compute_liquidation_close_amount` :1946 | same | `liquidation_close_amount_spec`: `1 ≤ close ≤ |pos|`; full ⇒ whole position; partial ⇒ remainder ≥ `min_liquidation_abs` and its margin at `mm+buffer` bps < MTM equity | proven | `proof_liq_partial_1_safety_after_liquidation` (pre-fee part) |
| same + `oracle_close_position_slice_core` :2056 | same | `liquidation_remainder_meets_target`: with entry = oracle, the remainder account is above `mm+buffer` margin (`is_above_margin_bps_mtm`) | proven | same |
| `accrue_funding` :2400 | `accrue_funding` | `accrue_funding_WF`; `set_funding_rate_WF` (:2457) | proven | — |
| `touch_account` :2523 | `touch_account` | `touch_account_WF` | proven | — |
| `touch_account` :2523, `accrue_funding` :2400, `settle_mark_to_oracle` :2539, `update_warmup_slope` :2354 | same | `touch_account_money`, `accrue_funding_money`, `settle_mark_to_oracle_money`, `update_warmup_slope_money`: vault, `c_tot`, insurance unchanged | proven | — |
| `accrue_funding` :2400 | `funding_delta` | `funding_split_drift`: one accrual of `a+b` slots vs two differ by ≤ 1 index unit, split never larger | proven | — |
| same | `accrue_funding` | `accrue_funding_small_lost`: `|price·rate·dt| < 10^4` ⇒ index unchanged, slot consumed (Finding 9) | proven | — |
| `settle_warmup_to_capital` :3490 (local copy, called at 2229 and by the crank) | `settle_warmup_to_capital` | `settle_warmup_cons`: vault unchanged, `c_tot + insurance ≤ vault` preserved (profit paid at the haircut is backed by the surplus); halves `warmLoss_spec`, `warmProfit_cons`; `pay_fee_debt_cons` (:1319); `haircut_payout` | proven | conservation part of `i5_*` / haircut harnesses |
| `charge_liquidation_fee_delta` :2011 | same | `charge_liq_fee_cons`: capital falls by exactly what insurance gains, vault unchanged, conservation kept, total fee ≤ `liquidation_fee_cap` | proven | — |
| `oracle_close_position_core` :2162 | same (via `closeRest`/`closeTail`, equal by `rfl`) | `close_core_cons`: conservation and vault unchanged in EVERY outcome (`Ok`, late `Overflow` after writes, panic) | proven | — |
| `keeper_crank` loop :1765–1876 | `crank_loop` | `crank_loop_idx`: cursor stays the start or `< MAX_ACCOUNTS` | proven | — |
| same | `crank_loop`, step `(idx+1) & mask` | `mask_succ`, `crank_loop_orbit`, `orbit_exactly_once`: after `n ≤ fuel = MAX_ACCOUNTS` iterations the cursor is `(start+n) mod MAX_ACCOUNTS`; the scanned slots are consecutive and pairwise distinct; a sweep reaches every slot exactly once | proven | — |
| `oracle_close_position_slice_core` :2056 | same (via `sliceRest`/`closeTail`, equal by `rfl`) | `slice_core_cons`: conservation and vault unchanged in every outcome | proven | — |
| all money-moving steps below | `Side idx` (conservation + the account's side conditions) | `side_set_pnl`, `side_setAcct`, `side_cap_to_ins`, `side_set_capital`, `side_pay_fee_debt` (:1319), `side_charge_maintenance`, `side_settle_warmup` (:3490), `side_touch` (:2523), `side_mark_best_effort` (:2574), `side_mark_checked` (:2539), `side_update_slope` (:2354), `side_set_slot` (:711) | proven | — |
| `settle_maintenance_fee` :1190 | same | `side_settle_maintenance`: every outcome, incl. `Undercollateralized` after the write | proven | — |
| `touch_account_for_liquidation` :1362, `touch_account_for_force_realize` :1340 | same | `side_touch_liq`, `side_touch_force` (every outcome) | proven | — |
| `oracle_close_position_core` :2162, `oracle_close_position_slice_core` :2056, `charge_liquidation_fee_delta` :2011 | same | `close_core_side`, `slice_core_side`, `charge_fee_side` (every outcome) | proven | — |
| `liquidate_at_oracle` :2242 | same | `liquidate_side`: vault unchanged, `c_tot + insurance ≤ vault` and the side conditions hold on EVERY path and outcome (partial close, `Overflow` fallback from the partly written state, follow-up full close, both fees, `Err`, panic) | proven | — |
| `touch_account_full` :2604 | same | `side_touch_full` (every outcome, incl. the final `Undercollateralized`) | proven | — |
| `keeper_crank` visit :1773–1858 | `crank_visit` | `side_crank_visit`: one visit (fee, funding, warmup, liquidation, dust force-close, force-realize, LP tracking; every swallowed error) keeps conservation, the vault and the visited account's side conditions | proven | — |
| `keeper_crank` :1703 (whole entry point) | `keeper_crank` | `keeper_crank_cursor`: every `Ok` crank stores `crank_cursor < MAX_ACCOUNTS` (the `as u16` at :1870 is exact, `usize_as_u16_lt`) and returns it as `last_cursor`; pieces `crank_loop_idx_lt`, `crank_loop_sweep_idx_lt`, `gc_cursor_frame` (`garbage_collect_dust` :1568 never moves the cursor, every outcome), `gc_scan_cursor`, `settle_for_crank_cursor` | proven | — |
| `accrue_funding` :2419 + `keeper_crank` :1730 | same | `accrue_funding_wedge`, `keeper_crank_wedged`: more than 31_536_000 slots without accrual at a nonzero stored rate → `accrue_funding` fails at every later slot and `keeper_crank` never succeeds again (result.md Finding 1) | proven | — |
| `compute_liquidation_close_amount` :1946, `liquidation_fee_for_abs` :2002, `is_above_margin_bps_mtm` :2924 | same | `liq_partial_ignores_fee`: concrete market where the partial close passes the target before the fee and fails it after, forcing the full close (Finding 2) | proven | — |
| `settle_maintenance_fee` :1220 / `_best_effort_for_crank` :1284 | `charge_maintenance` | `charge_maintenance_wrap_credits`: a saturated `fee × dt` wraps `due as i128` to −1 and credits the account (Finding 4) | proven | — |
| `update_warmup_slope` :2354 (`debug_assert!` :2373) | same | `warmup_assert_iff`, `update_warmup_slope_assert`: the assertion holds iff `period > 0` or profit to vest; vacuous after `sanitize_params` (Finding 7) | proven | — |
| `mark_pnl_for_position` :1910 (design note :69, `?` at :2584) | same | `mark_pnl_no_overflow`: within `|pos| ≤ 10^20` and prices `≤ 10^15` the mark is exact and never `Overflow` | proven | — |
| `RiskEngine.WF` (every field within its Rust width, slab and bitmap sizes) | all monadic operations | preserved in EVERY outcome by `keeper_crank_WF` (:1703), `liquidate_WF` (:2242), `touch_full_WF` (:2604), `crank_loop_WF`, `crank_visit_WF`, `gc_WF` (:1568), `close_core_WF` (:2162), `slice_core_WF` (:2056), `charge_fee_WF` (:2011), `touch_liq_WF` (:1362), `touch_force_WF` (:1340), `settle_maintenance_WF` (:1190); on success by `settle_warmup_WF` (:3490), `charge_maintenance_WF`, `best_effort_maintenance_WF` (:1257), `pay_fee_debt_WF` (:1319), `settle_mark_WF` (:2539), `mark_best_effort_WF` (:2574), `update_slope_WF` (:2354), `set_slot_WF` (:711), `free_slot_WF` (:1546). Preconditions: `MaxAccountsOk M`; `now`, oracle `u64`, rate `i64` (their Rust types) | proven | — |
| vault frame | all monadic operations | `keeper_crank_V`, `liquidate_V`, `crank_visit_V`, `crank_loop_V`, `gc_V`, `close_core_V`, `slice_core_V`, `charge_fee_V`, `touch_liq_V`, `touch_force_V`, `fee_V`, `v_warmup`, …: the vault is unchanged in EVERY outcome, with no precondition | proven | — |

## Open

- Conservation across a whole `keeper_crank`: the vault part is proven (`keeper_crank_V`: the vault
  never changes, any outcome); each step is proven (`accrue_funding_money`,
  `side_fee_best_effort` for the caller, `side_crank_visit` for every visit), but chaining two
  visits of DIFFERENT slots needs, for the second slot, `capital ≤ c_tot` and
  `max(pnl,0) ≤ pnl_pos_tot` after the first slot changed `c_tot`/`pnl_pos_tot`. That follows only
  from the aggregate invariant `c_tot = Σ capital`, `pnl_pos_tot = Σ max(pnl,0)`, which is not
  in `RiskEngine.WF` (Foundation gap 1). `garbage_collect_dust` (frees dust slots, capital 0) is
  also not covered for conservation (it is covered for `WF`, `gc_WF`).
- "A liquidation never leaves the account with more equity": not proven in Lean. Proven pieces:
  after `settle_mark_to_oracle_best_effort` (entry = oracle) the close realizes a zero mark
  (`mark_pnl_at_entry`, `equity_at_entry_indep`); the fee only moves capital to insurance
  (`charge_liq_fee_cons`); the amount closed never exceeds the position
  (`liquidation_close_amount_spec`). Remaining: the warmup conversion inside the close
  (`colada.rs:2229`). A real-number argument says it cannot raise the account's floored MTM
  equity. Converting `x` with `y = ⌊x·h/H⌋` leaves the remaining profit at ratio
  `(h−y)/(H−x) = h/H + δ/(H−x)` with `δ = x·h/H − y ∈ [0,1)`, so the total
  `y + (pnl−x)·(h−y)/(H−x) = pnl·h/H − δ·(1 − (pnl−x)/(H−x)) ≤ pnl·h/H`, and the floors only
  lower it. The write-off of negative PnL at 2236 runs only once capital is 0. Not formalized:
  it needs equity lemmas through `payDebt`.

## Axioms

`#print axioms` for each of the 263 theorems of `Proofs/Keeper.lean` (scratch file under
`TMPDIR`; output in `lane-h/tmp/axioms.txt`): 78 use `[propext, Classical.choice, Quot.sound]`,
66 `[propext, Quot.sound]`, 55 `[propext]`, 63 no axiom. No `sorryAx`, no `Lean.ofReduceBool`;
no `native_decide`, no `bv_decide`.

## Proof technique notes

- `AllPost m e Q`: `Q` holds on the state `m` leaves, whatever the outcome (`Ok`, `Err` after
  writes, panic). This is the property a swallowing caller (the crank) needs. The combinators
  (`AllPost_bind`, `_get_bind`, `_set_bind`, `_someOr_bind`, `_liftStep_bind`, `_tryR_bind`,
  `_throw_bind`, `_modify_bind`, `_ite`, `_accountAt`, `_strict`) follow the `do` desugaring.
  Join points are lifted with `lift_lets`, proven once, then made opaque with `clear_value`.
  This keeps every proof under 0.5 GB; a blanket `split` over `crank_visit` reached 2.2 GB.
- `keeper_crank_cursor` uses `OkSt` (the `Ok`-only analogue of `AllPost`) and a `kc_step` macro
  that walks the inlined `do` tree with `with_reducible` matching. Default-transparency matching
  hit the heartbeat limit by unfolding `crank_loop`.
- `keeper_crank_WF` uses the `kw_step` macro: each step's well-formedness fact is found by
  `assumption` once `refine` has fixed the state. The whole `Proofs/Keeper.lean` build peaks at
  1.1 GB RSS; every single proof stays under 0.61 GB.
- The vault frames use the `kv_step` macro. Every record write preserves `vault` definitionally,
  so the new state's fact is the old hypothesis (`assumption` up to defeq). Only `liftStep`
  results and the helper functions need lemmas (`v_*`).
- `closeRest`, `closeTail` and `sliceRest` are verbatim pieces of the Rust bodies. The
  `close_core_split` and `slice_core_split` theorems show by `rfl` that the specification is
  their composition, so the theorems are about the specification itself.

## Differences found between the Rust and the earlier draft or the Kani statements

- Kani `funding_p3_bounded_drift_between_opposite_positions` allows a drift of −2 per pair; the
  exact bound is −1 (payments of a pair sum to 0 or 1, `funding_pair_sum`).
- Kani `i5_*` warmup harnesses assume `pnl < 10^4`, `slots < 200`, `slope < 100`; the Lean
  statements hold for every value.
