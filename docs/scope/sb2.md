# Scope SB2: state-machine clauses closed after SB

Source: `percolator/spec.md` of `colada-engine` at commit 5a45cbd; clause map `docs/SPEC_MAP_SB.md`.
Every theorem is about the executable definitions the trace replay runs (`Percolator/Crank.lean`,
`Percolator/Liquidation.lean`, `Percolator/Trading.lean`, `Percolator/Vault.lean`, the three
`haircut_ratio` copies). Lean files (imported by `ColadaEngine.lean`):

- `Percolator/Proofs/SpecMapSB2xA.lean` — the funding frame of the crank: no step after the accrual
  (fee, funding settlement, warmup, liquidation, closes, dust collection) writes the stored rate,
  the global funding index or the accrual slot (`FR`); `accrue_FR`.
- `Percolator/Proofs/SpecMapSB2xB.lean` — Fund.9, Fund.10, Crank.3 on `keeper_crank`.
- `Percolator/Proofs/SpecMapSB2xC.lean` — Equity.6, Haircut.5, Bounds.1, Touch.4, Warmup.7.
- `Percolator/Proofs/SpecMapSB2xD.lean` — Trade.8 on `tradeAfter`, Trade.1 on `execute_trade`.
- `Percolator/Proofs/SpecMapSB2xF.lean` — Conv.5 on `warmupConvertCore`.
- `Percolator/Proofs/SpecMapSB2xH.lean` — Goals.5, Test.4: conversion progress on a crank visit.
- `Percolator/Proofs/SpecMapSB2xG.lean` — Goals.1 frames: liquidation and one crank visit write no other account (`FrP` of `Kani/FinalFLe.lean`).
- `Percolator/Proofs/SpecMapSB2xE.lean` — Liq.3 (loss part) on `oracle_close_position_core`.

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `keeper_crank`, `colada.rs:1703` (accrual 1730, rate 1734) | `keeper_crank` (`Percolator/Crank.lean`) | `keeper_crank_funding`, `keeper_crank_rate_next_interval_only` | proven, no hypothesis | — (no harness states anti-retroactivity; complements `proof_keeper_crank_advances_slot_monotonically`, kani.rs:2285) |
| crank visit / loop / dust collection, `colada.rs:1765–1903` | `crank_visit`, `crank_loop`, `garbage_collect_dust` | `f_crank_visit`, `f_crank_loop`, `f_gc`, `f_gc_scan` (every outcome, incl. errors and panics) | proven, no hypothesis | — |
| `liquidate_at_oracle` 2242, closes 2055/2161, liquidation fee | `liquidate_at_oracle`, `oracle_close_position_core`, `oracle_close_position_slice_core`, `charge_liquidation_fee_delta` | `f_liquidate`, `f_close_core`, `f_slice_core`, `f_charge_fee` | proven, no hypothesis | — |
| `accrue_funding`, `colada.rs:2400` | `accrue_funding` (`Percolator/Funding.lean`) | `accrue_FR` (the result depends only on the funding fields and the parameters) | proven | — |
| `settle_mark_to_oracle`, `colada.rs:2539`; `mark_pnl_for_position` 2490 | `Local.settle_mark_to_oracle`, both `mark_pnl_for_position` copies | `settle_mark_leaves_zero_mark`, `local_mark_at_entry`, `mark_at_entry` | proven, no hypothesis | — |
| `haircut_ratio` 938, `effective_pos_pnl` 971 | all three copies | `haircut_one_of_no_profit`, `effective_full_of_no_profit` | proven (`pnl < 2^127`, the `i128` range of PnL) | — |
| `execute_trade` 2999, `withdraw` 2758, `keeper_crank` 1712, `liquidate_at_oracle` 2254 | same | `execute_trade_oracle_bounds`, `withdraw_oracle_bounds`, `keeper_crank_oracle_bounds`, `liquidate_oracle_bounds` | proven; `touch_account_full` (2604) and `close_account` (1489) have no oracle check: row marked `differs` | — |
| `execute_trade` post-fill, `colada.rs:3418–3449` | `tradeAfter` (`Percolator/Trading.lean`) | `tradeAfter_steps` | proven, no hypothesis | — |
| `oracle_close_position_core`, `colada.rs:2162` (write-off 2219) | `oracle_close_position_core` (`Percolator/Liquidation.lean`) | `close_core_no_loss`, `acct_set_pnl_zero` | weaker than Liq.3: the loss part, for the full close; conversion and sweep are the call of `settle_warmup_to_capital` | complements `kani59_liquidation_conservation` |
| `execute_trade` gates, `colada.rs:3001, 3022–3031` | `tradeChecks` (`Percolator/Trading.lean`) | `execute_trade_fresh` | proven, no hypothesis | — |
| `settle_warmup_to_capital` clock restart, `colada.rs:3546–3561` | `warmupConvertCore` (`Percolator/Trading.lean`) | `conversion_restarts_clock`, `pf_fields` | proven (slot inside the slab, `PNL_i > 0`) | — |
| `liquidate_at_oracle` 2242; crank visit 1773–1858 | `liquidate_at_oracle`, `crank_visit` | `liquidate_Fr2`, `crank_visit_Fr` (helpers `closeRest_Fr2`, `close_core_Fr2`, `sliceRest_Fr2`, `slice_core_Fr2`, `touch_force_Fr`, `frP_mark`, `frP_warmup_crank`) | proven, no hypothesis, every outcome; Goals.1 stays `weaker` (dust collection not covered) | extends the one-slot frame of harnesses 59/60/66/67 (`FinalFLe`) to the whole liquidation and the crank visit |
| `settle_warmup_to_capital` (crank copy), `colada.rs:3490`, called at 1786 | `KeeperLocal.settle_warmup_to_capital` (`Percolator/Warmup.lean`) | `crank_conversion_progress`, `pay_fee_pnl`, `acct_setAcct_pnl` | proven (slot in the slab, PnL an `i128`, nothing reserved, `elapsed ≥ T`); Goals.5/Test.4 stay `weaker` | — |
| `touch_account_full`, `colada.rs:2604–2650` | `Local.touch_account_full` (`Percolator/Trading.lean`) | `touch_account_full_steps` | proven, no hypothesis | — |

Notes:
- `keeper_crank_funding`: every successful crank leaves the global index and accrual slot exactly
  as `accrue_funding` computes them from the INPUT state (so with the rate stored before the call)
  and leaves the caller's rate stored. The code stores the new rate before the visits (1734), not
  after the operation as Fund.9 orders it; `f_crank_loop` shows no visit can observe the difference
  through the funding state, so the statement is the clause's content.
- `liquidate_oracle_bounds` is for `Ok(true)`: on an unused slot the function returns `Ok(false)`
  before the oracle check (nothing written but the clock).

## Open

- Conv.6 (order independence up to rounding): not attempted. Goals.5/Test.4: that `keeper_crank` itself
  succeeds is not stated; `keeper_crank_wedged` (Keeper.lean) shows a state where it never does.
- Liq.3 for the partial close (`oracle_close_position_slice_core`) and the statement that the
  conversion and fee-debt sweep follow the close: not stated. Goals.1 (frame for liquidation and the crank), Agg.3, Warmup.5 and the other weaker rows
  are unchanged; Goals.1 lacks only the dust collection's frame.

## Axioms

`#print axioms` (scratch file under the lane's TMPDIR), every theorem a subset of
`[propext, Classical.choice, Quot.sound]`; no `bv_decide`, no `native_decide`:

| Theorem | Axioms |
|---|---|
| `keeper_crank_funding`, `keeper_crank_rate_next_interval_only`, `settle_mark_leaves_zero_mark`, `withdraw_oracle_bounds`, `keeper_crank_oracle_bounds`, `liquidate_oracle_bounds` | propext, Classical.choice, Quot.sound |
| `crank_conversion_progress`, `liquidate_Fr2`, `crank_visit_Fr`, `f_crank_loop`, `f_liquidate`, `accrue_FR`, `effective_full_of_no_profit`, `execute_trade_oracle_bounds`, `touch_account_full_steps`, `tradeAfter_steps`, `execute_trade_fresh`, `close_core_no_loss`, `conversion_restarts_clock` | propext, Quot.sound |
| `mark_at_entry`, `haircut_one_of_no_profit` | propext |

## Differences found between the Rust and the earlier draft or the Kani statements

- None against the draft or the Kani statements. Two clauses of `spec.md` (Bounds.1, Warmup.5) are
  not what the code does; both are marked `differs: see lane result` in the map.
