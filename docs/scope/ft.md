# Scope FT: invariants through `execute_trade`

Model: `ColadaEngine/Percolator/Trading.lean` (`execute_trade`, `tradeFill`, `tradeAfter`), the
Rust `percolator/src/colada.rs` 2978–3470. Proofs: `ColadaEngine/Percolator/Proofs/TradeInvPair.lean`
(namespace `ColadaEngine.Percolator.TradeInv`).

The method: carry `SlabInv` (exact aggregates + conservation + free list) through every step.
While the aggregates are exact, the capital and positive PnL of BOTH traders are inside `c_tot`
and `pnl_pos_tot` at every stage (`pair_le_aggregates`), so the single-account step lemmas compose
across the two accounts; the only global precondition left is the absence of saturation of
`pnl_pos_tot` at each PnL write.

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| `execute_trade` kind checks (`colada.rs:3011–3016`) | `tradeChecks` | `user_lp_distinct` | proven | — (precondition of every two-account step) |
| aggregates (`colada.rs:890–1000`) | `AggregatesExact` | `pair_le_aggregates`, `two_le_sum_map` | proven | part of 117–122 (pair facts) |
| `update_warmup_slope` (`colada.rs:2354`), warmup restart (3112, 3115, 3433, 3436) | `Local.update_warmup_slope`, `Local.restartWarmupIf` | `update_warmup_slope_slab`, `restartWarmupIf_slab` | proven | step of 117–122 |
| `settle_loss_only` (`colada.rs:3458`) | `settle_loss_only`, `settleLossCore` | `settle_loss_only_slab`, `sameSlab_settleLossCore`, `settleLossCore_ppt_le_max` | proven | step of 117–122 |
| both loss settlements of a trade (`colada.rs:3439–3440`) | `settle_loss_only` twice | `settle_loss_pair_slab` | proven | step of 117–122 |
| `execute_trade` end to end (`colada.rs:2978`) | `execute_trade` | — | open | 94, 95, 98, 117, 118, 119, 122 |

## Open

- **`SlabInv`/`Conserved` through the whole `execute_trade`.** Statement:
  `SlabInv M e → NoSat → execute_trade M m e l u now o size = .ok e' → SlabInv M e'`, with
  `NoSat` = "`pnl_pos_tot ≤ 2^127` before each PnL write of the trade" (the hypothesis of the
  existing `touch_account_aggregates`, `settle_mark_aggregates`, `set_pnl_inv`). Steps still to
  write: `settle_maintenance_fee` (local copy) at the `SlabInv` level; `tradeCommit` (both
  accounts, `c_tot − fee`, the projected `pnl_pos_tot`, and the `total_open_interest`, `net_lp_pos`,
  `lp_sum_abs`, `lp_max_abs` updates: these also need `Σ|position| ≤ u128::MAX` after the fill);
  the two warmup conversions of `tradeAfter` at the `SlabInv` level (`Q6.convert_inv` is the
  one-account piece); the composition in `tradeFill`.
- **`NoSat` from input bounds.** Not stated: the PnL written by funding (`|pos|·ΔF/10^6`), mark
  (`|pos|·|oracle − entry|/10^6`) and the fill (`|exec_size|·|oracle − exec_price|/10^6`) must be
  bounded from the input (`funding_payment_bounds`, `mark_pnl_exact` in `Proofs/Keeper.lean` are
  the pieces); then `pnl_pos_tot + 2·(those bounds) ≤ 2^127` on the input gives `NoSat`.
- **`PerAccountInv` (hence `CanonInv`) through `execute_trade`**: not attempted; the statement
  takes a hypothesis on both traders' `reserved_pnl` (e.g. `reserved_pnl = 0`, the case of every
  Kani harness).
- Item 4 (the error paths that return a mutated engine): the model's `execute_trade` returns no
  engine on error (`Except`), so there is nothing to state at this level.

## Axioms

`#print axioms` (scratch file under the lane TMPDIR):

| theorem | axioms |
|---|---|
| `pair_le_aggregates` | propext, Classical.choice, Quot.sound |
| `user_lp_distinct` | propext, Classical.choice, Quot.sound |
| `settle_loss_only_slab` | propext, Classical.choice, Quot.sound |
| `settle_loss_pair_slab` | propext, Classical.choice, Quot.sound |
| `restartWarmupIf_slab` | propext, Classical.choice, Quot.sound |
| `update_warmup_slope_slab` | propext, Classical.choice, Quot.sound |
| `sameSlab_settleLossCore` | propext |
| `two_le_sum_map` | propext, Quot.sound |
| `settleLossCore_ppt_le_max` | propext, Quot.sound |

No `sorryAx`, no custom axiom, no `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- `docs/scope/i.md` and `r5.md` tried to compose the single-account step lemmas with the pair
  facts `cap_u + cap_l ≤ c_tot` and `max(pnl_u,0) + max(pnl_l,0) ≤ pnl_pos_tot` as separate
  hypotheses. With exact aggregates carried as the step invariant these facts hold at every
  stage (`pair_le_aggregates`), so no pair hypothesis is needed; the saturation bound is the only
  global precondition.
