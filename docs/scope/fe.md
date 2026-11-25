# Scope FE — Kani harnesses 92, 94, 95, 96, 97, 98, 107 (`percolator/tests/kani.rs`), final round

Files: `ColadaEngine/Percolator/Kani/FinalFE*.lean` (namespace `ColadaEngine.Percolator.Kani.FinalFE`).
Earlier entries for these harnesses: `docs/scope/q7.md` (92–98), `docs/scope/r.md` (107).

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness |
|---|---|---|---|---|
| `effective_pos_pnl` (colada.rs:971), `haircut_ratio` (colada.rs:938) | `effective_pos_pnl`, `haircut_ratio` (`Percolator/Aggregates.lean`) | `FinalFE.rounding_slack_bound` (FinalFE107.lean); `FinalFE.payouts_le_residual`, `FinalFE.residual_lt_payouts_add_count` (Part3's `sum_effective_pos_pnl_le_residual`, `residual_lt_sum_effective_add_count` with only `pnl_pos_tot = Σ max(pnl,0)` instead of all exact aggregates, reusing their sub-lemmas); helper `FinalFE.clamp_pos_le_pnl_pos_tot` | proven under a stated hypothesis: `pnl_pos_tot · (vault − c_tot − insurance) ≤ u128::MAX` (P2 only; P1 for every value) | 107 `proof_rounding_slack_bound` |
| `close_account` (colada.rs:1489) with `touch_account_full` (colada.rs:2604) | `close_account` (`Percolator/Fees.lean`) with `Local.touch_account_full` (`Percolator/Trading.lean`) | `FinalFE.close_account_preserves_inv`, `FinalFE.close_account_flat_canon`, `FinalFE.close_account_flat_ok` (non-vacuity, FinalFE92.lean); step lemmas `FinalFE.FlatStep.touch_full`, `FlatStep.fee`, `FlatStep.setCapital`, `FlatStep.credit`, `FlatStep.modAcc`; reusing `Q7b.close_account_frees_slot`, `setAcct_inert_inv`, `free_slot_inv`, `Q6.set_capital_down_inv`, `Kani.touch_account_flat`, `Kani.settle_mark_flat`, `Kani.settle_warmup_used_ok` | proven (all three Ok-path assertions and the non-vacuity `assert_ok!`, with the harness's own preconditions) | 92 `proof_close_account_preserves_inv` |
| `deposit` → `execute_trade` → `liquidate_at_oracle` (colada.rs:2684, 2978, 2242) | `deposit` (`Vault.lean`), `execute_trade` (`Trading.lean`), liquidation (`Crank.lean`) | — | open (see Open) | 94 `proof_sequence_deposit_trade_liquidate` |
| `deposit` → `keeper_crank` → `withdraw` (colada.rs:2684, 1703, 2747) | `Vault.lean`, `Crank.lean` | — | open (see Open) | 95 `proof_sequence_deposit_crank_withdraw` |
| `execute_trade` (colada.rs:2978) | `execute_trade` (`Trading.lean`) | earlier: `Q7.execute_trade_noop_settled`, `Q7.execute_trade_funding_settled` (Part2Q7.lean) | partly proven (positions and funding settled; `canonical_inv` open) | 96 `proof_trade_creates_funding_settled_positions` |
| `keeper_crank` (colada.rs:1703) | `keeper_crank` | earlier: `Q7c.keeper_crank_last_crank_slot` (Part2Q7c.lean), `keeper_crank_WF`, `keeper_crank_V` (Proofs/Keeper.lean) | partly proven (`last_crank_slot`, WF, vault; `canonical_inv` open) | 97 `proof_crank_with_funding_preserves_inv` |
| `execute_trade` (colada.rs:2978) twice on two engines | `execute_trade` | — | open (see Open) | 98 `proof_variation_margin_no_pnl_teleport` |

### 92 in detail
`close_account_preserves_inv`: `CanonInv` after the close (exact aggregates, conservation, free list,
crank bounds, per-account clause of every remaining account), slot unused, `num_used` − 1. Hypotheses
are exactly the harness's: `CanonInv` before (`kani::assume`), the account's capital, PnL and position
are 0 (written by the harness), `MAX_ACCOUNTS ≤ u16::MAX` (constant). Every step of the settlement
on such an account is an account write that leaves capital, PnL, position and kind unchanged, or a
zero-amount capital/insurance move (`FlatStep.*`); the account is then freed by `free_slot_inv`.
`close_account_flat_ok` proves the harness's `assert_ok!`: the close succeeds whenever the slot is
used, the clock does not go back and the funding-index difference fits `i128` (both 0 in the harness).
For an account holding capital or PnL the settlement moves money and the general obligation of
`close_account_spec` (`htouch`) stays open (see Open).

### 107 in detail
Both assertions as one theorem, any number of accounts and any `MAX_ACCOUNTS`: P1 `Σ effective_pos_pnl ≤ vault − c_tot − insurance`
(no extra hypothesis beyond `vault ≤ u128::MAX` and `pnl_pos_tot = Σ max(pnl,0)`, the one aggregate the
harness sets by hand; its `c_tot` and insurance are arbitrary and unrelated to the zero capitals, so
Part3's statements, which assume all aggregates exact, did not cover the harness state);
P2 `residual − Σ < K` with `K` = number of used accounts with positive PnL, when under-backed
(`residual ≤ pnl_pos_tot`, the harness's `if`), some PnL positive (`pnl_a > 0`), and
`pnl_pos_tot · residual ≤ u128::MAX`. The last hypothesis replaces the per-account "product fits"
of `residual_lt_sum_effective_add_count` by one aggregate bound; the harness's bounds give `200 · 400`.
It is needed: `effective_pos_pnl` multiplies with `saturating_mul` (colada.rs:517), so outside it the
flooring slack is not bounded by `K`.

## Open
- 92 beyond the harness: `close_account` keeps `CanonInv` for an account that still holds capital or
  PnL. Statement: `CanonInv M e → close_account M (Local.touch_account_full M) e idx now o = .ok (e', c) →
  CanonInv M e'`. Needs `Local.touch_account_full` to keep `SlabInv` when funding, mark and warmup
  move PnL and capital (`close_account_spec`'s `htouch`), including bounds on `pnl_pos_tot` at every
  intermediate state (`touch_account_aggregates` needs `pnl_pos_tot ≤ 2^127`); not attempted.
- 94, 95, 97, the INV and conservation halves at crank level: `keeper_crank` keeping `Cons` (or
  `CanonInv`). wt/h's `side_crank_visit` keeps `Side idx` for the visited slot only; chaining visits
  needs an aggregate invariant (e.g. `Σ capital ≤ c_tot` and `Σ max(pnl,0) ≤ pnl_pos_tot` over used
  slots) that every visit step keeps; no such lemma exists yet. Not attempted in the time box.
- 96 INV half: `CanonInv` after `execute_trade` (same obstacle as harness 79). Not attempted.
- 98: two concrete trade sequences on two engines; needs `execute_trade` evaluated end to end for
  symbolic prices. Not attempted.

## Axioms
| Theorem | Axioms |
|---|---|
| `FinalFE.rounding_slack_bound` | propext, Classical.choice, Quot.sound |
| `FinalFE.clamp_pos_le_pnl_pos_tot` | propext, Quot.sound |
| `FinalFE.payouts_le_residual` | propext, Classical.choice, Quot.sound |
| `FinalFE.residual_lt_payouts_add_count` | propext, Classical.choice, Quot.sound |
| `FinalFE.close_account_preserves_inv` | propext, Classical.choice, Quot.sound |
| `FinalFE.close_account_flat_canon` | propext, Classical.choice, Quot.sound |
| `FinalFE.FlatStep.touch_full` | propext, Classical.choice, Quot.sound |
| `FinalFE.FlatStep.fee` | propext, Classical.choice, Quot.sound |
| `FinalFE.close_account_flat_ok` | propext, Classical.choice, Quot.sound |
No `sorry`, `native_decide`, `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements
- 107: the harness's state is not reachable through the API (`c_tot` written freely while both
  capitals are 0), so only `pnl_pos_tot` exactness may be assumed; the theorem uses only that.
- 107: the harness bounds PnL by 100 and the vault by 400; the slack assertion holds for every value
  exactly when no `pos_pnl · h_num` saturates; `pnl_pos_tot · residual ≤ u128::MAX` is a sufficient
  aggregate form of that condition.
