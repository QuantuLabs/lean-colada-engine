# Scope K: differential vectors and traces for `percolator/` (Rust side)

Lane K writes no Lean: it produces the inputs and exact Rust outputs that a Lean specification
of the Percolator-derived state machine must reproduce. Format: `docs/TRACES.md`. Coverage:
`diff/sample/PERCOLATOR_COVERAGE.md` (200,000 trace steps, 115 traces, 20,000 vectors per function).

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| `I128`/`U128`, every inherent and trait method (`i128.rs:236-928`, 72 files) | - (to write) | - | vectors only | - |
| `RiskEngine::mark_pnl_for_position` (`colada.rs:1910`) | - | - | vectors + trace | - |
| `RiskEngine::signed_residual` (`colada.rs:959`), `haircut_ratio` (`:938`), `effective_pos_pnl` (`:971`), `effective_equity` (`:987`) | - | - | vectors + views | - |
| `withdrawable_pnl` (`:2328`), `compute_liquidation_close_amount` (`:1946`), `account_equity` (`:2877`), `account_equity_mtm_at_oracle` (`:2892`), `is_above_margin_bps_mtm` (`:2924`), `is_above_maintenance_margin_mtm` (`:2941`) | - | - | vectors + views | - |
| `require_fresh_crank` (`:1654`), `require_recent_full_sweep` (`:1665`), `risk_reduction_threshold` (`:1474`), `is_used` (`:836`), `check_conservation` (`:3601`) | - | - | vectors/views | - |
| `RiskEngine::new` (`:735`), `init_in_place` (`:789`) | - | - | vectors + trace step 0 | - |
| the 30 public `&mut self` methods (`:789` ... `:3689`, list in TRACES.md) | - | - | traces, 30/30 ops | - |
| private helpers `add_u128` ... `u128_to_i128_clamped` (`:503-586`) | - | - | reached only through callers | - |

## Open

- Outcomes never produced by 200,000 steps: `touch_account: Overflow`, `settle_mark_to_oracle:
  Overflow` (need `|position| x |price diff|` or `|position| x |ΔF|` above 2^127; positions are
  capped at 10^20 by `execute_trade` and prices at 10^15 by every op that checks them, but
  `settle_mark_to_oracle` does not check `oracle_price`, so `u64::MAX` x 10^20 would overflow: a
  directed setup is still to write), `init_in_place: Overflow` in a trace (only reachable on an
  all-zero engine; hit in `percolator.RiskEngine.init_in_place` vectors).
- Candidate unreachability theorem: `close_account` cannot return `Undercollateralized` from
  its `pnl < 0` branch (`colada.rs:1522`) after `touch_account_full` succeeded, because
  `settle_warmup_to_capital` zeroes any negative PnL left after capital (`:3510`). The trace
  reports only the variant, not the line, so this is not settled by the traces.
- Unreachable inner error: `alloc_slot` `Overflow` (`:1006`): `num_used_accounts < max_accounts
  <= MAX_ACCOUNTS` before it, and only `alloc_slot`/`free_slot` touch the free list.
- `NotAnLPAccount`, `PositionSizeMismatch` are never returned by the engine itself; they occur
  only as a matcher error passed through `execute_trade`.
- Dead private code (compiler): `div_u128`, `for_each_used_mut`, `count_used`,
  `touch_account_for_crank`, `liq_priority_score`.
- 4-account (Kani) build: not generated (needs `cfg(kani)` and the `kani` crate).

## Axioms

None: no Lean in this scope.

## Differences found between the Rust and the earlier draft or the Kani statements

- `check_conservation` (`colada.rs:3601`) returns `false` on a state reached by four honest
  calls: its `net_mark` uses `mark_pnl_for_position`, whose `checked_div(1_000_000)` truncates a
  LOSS toward zero, so a losing position's loss is under-counted by up to 1 unit and `expected`
  exceeds `vault`. Any theorem "the engine preserves `check_conservation`" is false as stated;
  the floor-rounded version must be used. Numbers: lane result.md.
- The `I128`/`U128` used by Kani (`cfg(kani)`, `i128.rs:20-232`, `394-640`) is a different
  type from the one the program runs (`[u64; 2]`, `i128.rs:236-392`, `640-928`); the Kani
  version has no `I128: Mul<i128>`. The vectors pin the program's version.
- `execute_trade` credits the trading fee to the user's `fee_credits` (`colada.rs:3350`) after
  taking it from capital: the fee pre-pays later maintenance fees.
