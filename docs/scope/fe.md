# Scope FE — Kani harnesses 92, 94, 95, 96, 97, 98, 107 (`percolator/tests/kani.rs`), final round

Files: `ColadaEngine/Percolator/Kani/FinalFE*.lean` (namespace `ColadaEngine.Percolator.Kani.FinalFE`).
Earlier entries for these harnesses: `docs/scope/q7.md` (92–98), `docs/scope/r.md` (107).

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness |
|---|---|---|---|---|
| `effective_pos_pnl` (colada.rs:971), `haircut_ratio` (colada.rs:951) | `effective_pos_pnl`, `haircut_ratio` (`Percolator/Aggregates.lean`) | `FinalFE.rounding_slack_bound` (FinalFE107.lean), reusing `Kani.sum_effective_pos_pnl_le_residual`, `Kani.residual_lt_sum_effective_add_count` (Part3.lean); helper `FinalFE.clamp_pos_le_pnl_pos_tot` | proven under a stated hypothesis: `pnl_pos_tot · (vault − c_tot − insurance) ≤ u128::MAX` (P2 only; P1 for every value) | 107 `proof_rounding_slack_bound` |

### 107 in detail
Both assertions as one theorem, any number of accounts and any `MAX_ACCOUNTS`: P1 `Σ effective_pos_pnl ≤ vault − c_tot − insurance`
(no extra hypothesis beyond `vault ≤ u128::MAX` and exact aggregates, which the harness sets by hand);
P2 `residual − Σ < K` with `K` = number of used accounts with positive PnL, when under-backed
(`residual ≤ pnl_pos_tot`, the harness's `if`), some PnL positive (`pnl_a > 0`), and
`pnl_pos_tot · residual ≤ u128::MAX`. The last hypothesis replaces the per-account "product fits"
of `residual_lt_sum_effective_add_count` by one aggregate bound; the harness's bounds give `200 · 400`.
It is needed: `effective_pos_pnl` multiplies with `saturating_mul` (colada.rs:517), so outside it the
flooring slack is not bounded by `K`.

## Open

## Axioms
| Theorem | Axioms |
|---|---|
| `FinalFE.rounding_slack_bound` | propext, Classical.choice, Quot.sound |
| `FinalFE.clamp_pos_le_pnl_pos_tot` | propext, Quot.sound |
No `sorry`, `native_decide`, `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements
- 107: the harness bounds PnL by 100 and the vault by 400; the slack assertion holds for every value
  exactly when no `pos_pnl · h_num` saturates; `pnl_pos_tot · residual ≤ u128::MAX` is a sufficient
  aggregate form of that condition.
