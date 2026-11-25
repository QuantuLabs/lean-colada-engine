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

## Open

- `RiskEngine.WF` preservation by `keeper_crank`, `liquidate_at_oracle`, `touch_account_full`:
  not attempted for the monadic operations (the frame through `EngM` is not yet set up).
- Conservation (`c_tot + insurance ≤ vault`) through liquidation and the warmup profit
  conversion: not attempted yet.
- Crank cursor `< MAX_ACCOUNTS` and the sweep visiting every index once: not attempted yet.
- "A liquidation never leaves the account with more equity": not attempted yet.

## Axioms

`#print axioms` for every theorem of `Proofs/Keeper.lean`: only `propext`, `Classical.choice`,
`Quot.sound` (several use only `propext`). No `sorryAx`, no `Lean.ofReduceBool`; no `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- Kani `funding_p3_bounded_drift_between_opposite_positions` allows a drift of −2 per pair; the
  exact bound is −1 (payments of a pair sum to 0 or 1, `funding_pair_sum`).
- Kani `i5_*` warmup harnesses assume `pnl < 10^4`, `slots < 200`, `slope < 100`; the Lean
  statements hold for every value.
