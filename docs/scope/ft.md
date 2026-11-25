# Scope FT: invariants through `execute_trade`

Model: `ColadaEngine/Percolator/Trading.lean` (`execute_trade`, `tradeFill`, `tradeSettle`,
`tradeCommit`, `tradeAfter`), the Rust `percolator/src/colada.rs` 2978–3565. Proofs, namespace
`ColadaEngine.Percolator.TradeInv`:

- `Proofs/TradeInvPair.lean` — traders inside exact aggregates, loss settlement, warmup slope.
- `Proofs/TradeInvCommit.lean` — the commit of a fill.
- `Proofs/TradeInvSettle.lean`, `Proofs/TradeInvKind.lean`, `Proofs/TradeInvPhases.lean` — the
  settlement phase (funding, mark, warmup restart, maintenance fee) and the kinds it keeps.
- `Proofs/TradeInvAfter.lean` — the after-commit phase.
- `Proofs/TradeInvFill.lean` — `NoSat`, the fill and `execute_trade` end to end.
- `Proofs/TradeInvNoSat.lean` — the open-interest clause of `NoSat` from position bounds.
- `Proofs/TradeInvCrank.lean` — `CrankBounds` through `execute_trade`.

The method: carry `SlabInv` (exact aggregates + conservation + free list) through every step.
While the aggregates are exact, the capital and positive PnL of BOTH traders are inside `c_tot`
and `pnl_pos_tot` at every stage (`pair_le_aggregates`), so the single-account step lemmas compose
across the two accounts. The only global precondition is `NoSat`: no `u128` sum saturates.

## Main statements

```lean
structure NoSat (M : Nat) (e : RiskEngine) (l u now o px : Nat) (x : Int) : Prop where
  oi : e.total_open_interest + 2 * MAX_POSITION_ABS ≤ U128_MAX
  settle : ∀ e1 e2 e3, Local.touch_account M e u = .ok e1 → Local.touch_account M e1 l = .ok e2 →
    Local.settle_mark_to_oracle M e2 u o = .ok e3 →
    e.pnl_pos_tot ≤ 2 ^ 127 ∧ e1.pnl_pos_tot ≤ 2 ^ 127 ∧ e2.pnl_pos_tot ≤ 2 ^ 127 ∧
      e3.pnl_pos_tot ≤ 2 ^ 127
  fill : ∀ es una lna fee g, tradeSettle M e l u now o = .ok (es, una, lna) →
    tradeLegs (Local.acc es u) (Local.acc es l) o px fee x = .ok g →
    es.pnl_pos_tot + clamp_pos_i128 g.new_user_pnl + clamp_pos_i128 g.new_lp_pnl < 2 ^ 127

theorem execute_trade_slab {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hinv : SlabInv M e)
    (hpos : (acct e u).position_size ≠ I128_MIN ∧ (acct e l).position_size ≠ I128_MIN)
    (hns : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      NoSat M { e with current_slot := now } l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e') : SlabInv M e'

theorem execute_trade_conserved … (same hypotheses) … : Conserved e'
```

`NoSat` is stated once. `oi` is a bound on the input. `settle` and `fill` bound
`pnl_pos_tot` at the states where the trade writes a PnL: they are exactly the room the
saturating adds of `set_pnl` (`colada.rs:898`) and of the projected total (`colada.rs:3186–3194`)
need; no later step raises `pnl_pos_tot` (`settle_loss_only_ppt_le`, `settle_warmup_slab`), so
one bound after the commit covers the whole after-commit phase.

## Table

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| `execute_trade` checks (`colada.rs:2995–3016`) | `tradeChecks` | `user_lp_distinct`, `tradeChecks_used` | proven | — (preconditions of every two-account step) |
| aggregates (`colada.rs:890–1000`) | `AggregatesExact` | `pair_le_aggregates`, `two_le_sum_map`, `ppt_le_of_slot` | proven | pair facts of 117–122 |
| funding in `touch_account` (`colada.rs:2479–2530`) | `Local.touch_account` | `local_touch_account_slab`, `fundingPayStep_shape`, `room_fit` | proven (room `pnl_pos_tot ≤ 2^127`) | step of 117–122 |
| `settle_mark_to_oracle` (`colada.rs:2539`) | `Local.settle_mark_to_oracle` | `local_settle_mark_slab` | proven (same room) | step of 117–122 |
| `settle_maintenance_fee` (`colada.rs:1190`, 1209–1240) | `Local.settle_maintenance_fee`, `Local.maintenanceFeeCharge` | `local_settle_maintenance_fee_slab`, `maintenanceFeeCharge_slab`, `set_capital_c_tot_down` | proven | step of 117–122 |
| settlement phase (`colada.rs:3079–3122`) | `tradeSettle` | `tradeSettle_slab`, `tradeSettle_sameKind` | proven (room at the four PnL writes) | step of 117–122 |
| `update_warmup_slope` (`colada.rs:2354`), warmup restart (3112, 3115, 3433, 3436) | `Local.update_warmup_slope`, `Local.restartWarmupIf` | `update_warmup_slope_slab`, `restartWarmupIf_slab`, `restartWarmupIf_pnl` | proven | step of 117–122 |
| `settle_loss_only` (`colada.rs:3458`) | `settle_loss_only`, `settleLossCore` | `settle_loss_only_slab`, `settle_loss_only_ppt_le`, `settle_loss_only_core`, `sameSlab_settleLossCore`, `settleLossCore_ppt_le_max` | proven | step of 117–122 |
| both loss settlements (`colada.rs:3439–3440`) | `settle_loss_only` twice | `settle_loss_pair_slab` | proven | step of 117–122 |
| `settle_warmup_to_capital` (`colada.rs:3490–3565`) | `settle_warmup_to_capital`, `warmupConvertCore` | `settle_warmup_slab`, `warmupConvertCore_pnl_le`, `settle_warmup_core`, `sub_matured_bounds` | proven (room `pnl_pos_tot < 2^127`) | step of 117–122 |
| after-commit phase (`colada.rs:3428–3449`) | `tradeAfter` | `tradeAfter_slab` | proven | step of 117–122 |
| trade legs (`colada.rs:3136–3184`) | `tradeLegs` | `tradeLegs_pnl_range`, `ne_min_of_abs_le`, `chkI_range` | proven | — |
| commit (`colada.rs:3350–3416`) | `tradeCommit` | `tradeCommit_slab`, `tradeCommit_ppt`, `tradeCommit_pnl`, `projectPnlPosTot_exact`, `deltaUpdate_exact`, `sat_abs_toNat` | proven (room for `pnl_pos_tot` and open interest) | 117–122 (commit) |
| fill (`colada.rs:3076–3449`) | `tradeFill` | `tradeFill_slab` | proven under `NoSat` | 117–122 |
| `execute_trade` end to end (`colada.rs:2978`) | `execute_trade` | `execute_trade_slab`, `execute_trade_conserved` | proven under `NoSat` and PA2 of the two traders | 94, 95, 98, 117, 118, 119, 122 (slab invariant and conservation part) |
| `NoSat.oi` from input bounds | `NoSat` | `noSat_oi_of_bounds`, `sum_map_le_mul` | proven | — |
| `execute_trade` and `CrankBounds` (`max_accounts`, cursors) | `CrankBounds` | `execute_trade_crankBounds`, `cb_tradeFill`, `cb_tradeSettle`, `cb_tradeCommit`, `cb_tradeAfter`, step lemmas `cb_*` | proven, no hypothesis | `canonical_inv` structural part of 94, 95, 98, 117–122 |
| `execute_trade` with `PerAccountInv` (hence `CanonInv`) | `PerAccountInv`, `CanonInv` | — | open | — |

## Open

- **`NoSat` from input bounds.** `oi` follows from per-account position bounds
  (`noSat_oi_of_bounds`: every used `|position| ≤ MAX_POSITION_ABS` and
  `(M + 2)·MAX_POSITION_ABS ≤ u128::MAX`). For `settle` and `fill` the
  target is: if the input `pnl_pos_tot` plus twice a bound on each PnL change of the trade is at
  most `2^127`, then `NoSat`. The PnL changes are funding (`|pos|·ΔF/10^6`), mark
  (`|pos|·|oracle − entry|/10^6`) and the fill (`|exec_size|·|oracle − exec_price|/10^6`); the
  pieces are `funding_payment_bounds` and `mark_pnl_exact` in `Proofs/Keeper.lean`. Not written
  in this scope.
- **`PerAccountInv` (hence `CanonInv`) through `execute_trade`.** `SlabInv` (`execute_trade_slab`)
  and `CrankBounds` (`execute_trade_crankBounds`) are proven; `PerAccountInv` is not. Target:
  `CanonInv M e → (acct e u).reserved_pnl = 0 → (acct e l).reserved_pnl = 0 → NoSat … →
  execute_trade M m e l u now o size = .ok e' → CanonInv M e'`. The statement takes a
  hypothesis on both traders' `reserved_pnl` (`reserved_pnl = 0` is the case of every Kani
  harness). PA1, PA2 and PA4 for the two traders through each step are not written in this scope.
- **Item 4 (error paths).** The model's `execute_trade` returns no engine on error (`Except`),
  so there is nothing to state at this level.

## Axioms

`#print axioms` (scratch files `ax.lean`, `ax2.lean`, `ax3.lean`, `ax4.lean`, `ax5.lean` under the lane TMPDIR):

| theorem | axioms |
|---|---|
| `execute_trade_slab`, `execute_trade_conserved`, `tradeFill_slab`, `tradeAfter_slab`, `tradeSettle_slab`, `tradeCommit_slab` | propext, Classical.choice, Quot.sound |
| `settle_warmup_slab`, `warmupConvertCore_pnl_le`, `settle_loss_only_ppt_le`, `settle_loss_only_core`, `settle_warmup_core`, `sub_matured_bounds` | propext, Classical.choice, Quot.sound |
| `local_touch_account_slab`, `local_settle_mark_slab`, `maintenanceFeeCharge_slab`, `local_settle_maintenance_fee_slab` | propext, Classical.choice, Quot.sound |
| `tradeLegs_pnl_range`, `chkI_range`, `tradeChecks_used` | propext, Classical.choice, Quot.sound |
| `pair_le_aggregates`, `user_lp_distinct`, `settle_loss_only_slab`, `settle_loss_pair_slab`, `restartWarmupIf_slab`, `update_warmup_slope_slab` | propext, Classical.choice, Quot.sound |
| `ppt_le_of_slot`, `restartWarmupIf_pnl`, `tradeSettle_sameKind`, `tradeCommit_ppt`, `tradeCommit_pnl`, `ne_min_of_abs_le` | propext, Quot.sound |
| `room_fit`, `fundingPayStep_shape`, `set_capital_c_tot_down` | propext, Quot.sound |
| `two_le_sum_map`, `settleLossCore_ppt_le_max`, `projectPnlPosTot_exact`, `deltaUpdate_exact`, `sum_map_le` | propext, Quot.sound |
| `sameSlab_settleLossCore`, `sat_abs_toNat` | propext |
| `posPart_eq_clamp` | none |
| `execute_trade_crankBounds`, `cb_tradeFill`, `cb_tradeAfter`, `cb_settle_warmup`, `cb_settle_loss_only` | propext, Classical.choice, Quot.sound |
| `cb_tradeCommit`, `cb_tradeSettle`, `cb_settle_mark`, `cb_touch_account`, `cb_fundingPayStep`, `noSat_oi_of_bounds`, `sum_map_le_mul` | propext, Quot.sound |
| `cb_settle_maintenance_fee` | propext |
| `cb_maintenanceFeeCharge`, `cb_restartWarmupIf`, `cb_update_warmup_slope` | none |

No `sorryAx`, no custom axiom, no `native_decide`, no `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- `docs/scope/i.md` and `r5.md` tried to compose the single-account step lemmas with the pair
  facts `cap_u + cap_l ≤ c_tot` and `max(pnl_u,0) + max(pnl_l,0) ≤ pnl_pos_tot` as separate
  hypotheses. With exact aggregates carried as the step invariant these facts hold at every
  stage (`pair_le_aggregates`), so no pair hypothesis is needed.
- The mission's item 2 reads `Conserved e → NoSat → execute_trade … = .ok e' → Conserved e'`.
  The proof takes `SlabInv M e` (which contains `Conserved e`): the commit lowers `c_tot` by the
  fee and the profit conversion credits capital from the vault surplus, both computed from
  `c_tot`, so the step needs `c_tot = Σ capital` and `pnl_pos_tot = Σ max(pnl, 0)`, not only the
  inequality.
- The room after the commit is strict (`< 2^127`): profit conversion rewrites the PnL through
  `set_pnl` and needs `pnl < 2^127` for the `u128 → i128` cast of the converted amount
  (`warmupConvertCore`, `u128_as_i128 x`), which the bound on `pnl_pos_tot` gives.
- The open-interest update (`colada.rs:3383`) is exact only when no trader position is
  `i128::MIN` (`saturating_abs`); the theorem takes PA2 for the two traders (`hpos`). The new
  positions need no hypothesis: `tradeLegs` bounds them by `MAX_POSITION_ABS`.
