# Scope R — Kani harnesses 99–147 of `percolator/tests/kani.rs`, restated for every value

Numbering is the order of `#[kani::proof]` in `percolator/tests/kani.rs` (commit 5a45cbd).
Kani proved these for `MAX_ACCOUNTS = 4` and narrow value ranges; every theorem below holds for
every `MAX_ACCOUNTS` and every value. Files: `ColadaEngine/Percolator/Kani/Part3.lean` (slab
helpers, haircut), `Part3b.lean` (matcher trust boundary), `Part3c.lean` (funding),
`Part3d.lean` (mark, loss settlement, warmup frame), `Part3e.lean` (warmup, on wt/i's proofs). Model functions used are the ones each
operation calls (wt/g `Aggregates`, wt/h `Funding`, wt/i `Trading`/`Utilities`); the local
copies (`KeeperLocal` for wt/h, `Local` for wt/i) are proven equal to wt/g's helpers (`local_*_eq` by `rfl`, `tl_*_eq` in `Part3d`).

## Harnesses

| # | Harness | Rust | Lean theorem | Status | Kani assumptions dropped | Kept (as hypotheses) |
|---|---|---|---|---|---|---|
| 99 | proof_trade_pnl_zero_sum | kani.rs:4917 | — | open | | |
| 100 | kani_no_teleport_cross_lp_close | kani.rs:5001 | — | open | | |
| 101 | kani_rejects_invalid_matcher_output | kani.rs:5138 | `Part3b.execute_trade_invalid_error` + `opposite_sign_invalid` | proven | fixed params, capitals 10⁶, size 10⁶ | pre-matcher checks pass (`hs`,`hc`); `size ≠ 0` |
| 102 | kani_cross_lp_close_no_pnl_teleport | kani.rs:5237 | — | open | | |
| 103 | proof_haircut_ratio_formula_correctness | kani.rs:5306 | `Part3.haircut_ratio_closed_form` (+ wt/g `haircut_ratio_le_one`) | proven | all values ≤ 10⁵, `c_tot ≤ vault`, `ins ≤ vault − c_tot` | `vault ≤ u128::MAX` (WF) |
| 104 | proof_effective_equity_with_haircut | kani.rs:5385 | `Part3.effective_pos_pnl_lt_when_underbacked` (+ wt/g `effective_equity_le`) | proven | values ≤ 100, `pnl ≤ pnl_pos_tot` | `vault ≤ u128::MAX`; under-backed |
| 105 | proof_principal_protection_across_accounts | kani.rs:5478 | `Part3d.settle_warmup_others_fixed`, `Part3e.settle_warmup_pnl_nonneg` (+ wt/i `settleLossCore_consAt`, `warmupConvertCore_consAt`) | proven (B untouched; A ends with pnl ≥ 0, stronger than Kani's `pnl ≥ 0 ∨ capital = 0`; conservation by wt/i) | two accounts, capital ≤ 10⁴, loss ≤ 2·10⁴ | none for the frame |
| 106 | proof_profit_conversion_payout_formula | kani.rs:5548 | `Part3e.settle_warmup_payout`, `payout_le`, `payout_lt_when_underbacked` | proven (capital +payout, PnL −x, payout ≤ x, payout < x when under-backed); see F1 for what `payout` loses when `x·h_num` overflows | capital ≤ 500, pnl ≤ 250, vault ≤ 2000, `x = pnl` | slot in slab; `0 < pnl`; no fee debt; `0 < x`; (strict clause) vault a `u128` |
| 107 | proof_rounding_slack_bound | kani.rs:5628 | `Part3.sum_effective_pos_pnl_le_residual`, `Part3.residual_lt_sum_effective_add_count` | FALSE beyond Kani's bounds as stated (F1); proven for any number of accounts: Σ payouts ≤ surplus always, and slack < K whenever every `max(pnl,0)·h_num` fits `u128` | 2 accounts, PnL ≤ 100, vault ≤ 400 | `vault ≤ u128::MAX`; aggregates exact; (slack) under-backed, products fit `u128` |
| 108 | proof_liveness_after_loss_writeoff | kani.rs:5691 | — | open | | |
| 109 | proof_gap1_touch_account_err_no_mutation | kani.rs:5897 | `Part3c.touch_account_overflow` (+ example on the harness inputs) | proven | the single concrete state | used slot, index moved, position ≠ 0, payment overflows |
| 110 | proof_gap1_settle_mark_err_no_mutation | kani.rs:5957 | `Part3d.settle_mark_overflow` (+ example on the harness inputs) | proven | the single concrete state | slot < M, used, position ≠ 0, mark computable, add overflows |
| 111 | proof_gap1_crank_with_fees_preserves_inv | kani.rs:6019 | — | open (fee step: wt/g `settle_maintenance_fee_inv`) | | |
| 112 | proof_gap2_rejects_overfill_matcher | kani.rs:6079 | `execute_trade_invalid_error` + `overfill_invalid` | proven | fixed state | `size ≠ 0`, `|size| ≤ MAX_POSITION_ABS` (pre-checks) |
| 113 | proof_gap2_rejects_zero_price_matcher | kani.rs:6104 | `execute_trade_invalid_error` + `zero_price_invalid` | proven | fixed state | pre-checks pass |
| 114 | proof_gap2_rejects_max_price_exceeded_matcher | kani.rs:6129 | `execute_trade_invalid_error` + `max_price_plus_one_invalid` | proven | fixed state | pre-checks pass |
| 115 | proof_gap2_rejects_extreme_deviation_matcher | kani.rs:6154 | `execute_trade_invalid_error` + `half_price_invalid` | proven | fixed state, deviation limit 1000 | `0 < oracle ≤ MAX_ORACLE_PRICE`; limit < 5000 bps |
| 116 | proof_gap2_execute_trade_err_preserves_inv | kani.rs:6182 | (`execute_trade_invalid_error`) | vacuous (F2) | | |
| 117 | proof_gap3_conservation_trade_entry_neq_oracle | kani.rs:6233 | — | open | | |
| 118 | proof_gap3_conservation_crank_funding_positions | kani.rs:6296 | — | open | | |
| 119 | proof_gap3_multi_step_lifecycle_conservation | kani.rs:6354 | — | open | | |
| 120 | proof_gap4_trade_extreme_price_no_panic | kani.rs:6417 | — | open | | |
| 121 | proof_gap4_trade_extreme_size_no_panic | kani.rs:6485 | — | open | | |
| 122 | proof_gap4_trade_partial_fill_diff_price_no_panic | kani.rs:6552 | — | open | | |
| 123 | proof_gap4_margin_extreme_values_no_panic | kani.rs:6590 | — | open | | |
| 124 | proof_gap5_fee_settle_margin_or_err | kani.rs:6632 | — | open | | |
| 125 | proof_gap5_fee_credits_trade_then_settle_bounded | kani.rs:6701 | — | open | | |
| 126 | proof_gap5_fee_credits_saturating_near_max | kani.rs:6766 | — | open | | |
| 127 | proof_gap5_deposit_fee_credits_conservation | kani.rs:6819 | wt/g `deposit_fee_credits_inv` (conservation) | proven (conservation); exact vault/insurance/credit deltas open | | |
| 128 | proof_set_pnl_maintains_pnl_pos_tot | kani.rs:6883 | wt/g `set_pnl_aggregates` | proven | one account, |pnl| < 10⁵ | `pnl_pos_tot + max(new,0) ≤ u128::MAX` (Open O1) |
| 129 | proof_set_capital_maintains_c_tot | kani.rs:6915 | wt/g `set_capital_aggregates` | proven | one account, capital < 10⁵ | increase does not overflow `c_tot` |
| 130 | proof_force_close_with_set_pnl_preserves_invariant | kani.rs:6949 | `Part3.force_close_aggregates` | proven | |pos| < 10⁴, prices < 10⁷, one account | account not an LP; `pnl_pos_tot + max(new,0) ≤ u128::MAX` |
| 131 | proof_multiple_force_close_preserves_invariant | kani.rs:7002 | `force_close_aggregates` applied twice | proven | two accounts, |pos| < 5000 | as 130, per step |
| 132 | proof_haircut_ratio_bounded | kani.rs:7058 | wt/g `haircut_ratio_le_one` | proven | all bounds | none |
| 133 | proof_effective_pnl_bounded_by_actual | kani.rs:7090 | wt/g `effective_pos_pnl_le` | proven | all bounds | none |
| 134 | proof_recompute_aggregates_correct | kani.rs:7119 | — | open (O2) | | |
| 135 | proof_NEGATIVE_bypass_set_pnl_breaks_invariant | kani.rs:7159 | `Part3.direct_pnl_write_keeps_aggregates_iff` | proven (exact condition; F3) | |pnl| < 5·10⁴ | exact aggregates; slot used, in slab |
| 136 | proof_settle_mark_to_oracle_preserves_inv | kani.rs:7202 | `Part3d.settle_mark_frame`, `settle_mark_conservation`, `settle_mark_aggregates` | proven | small positions, ≤ 4 accounts | slot in slab; `pnl_pos_tot ≤ 2¹²⁷` (aggregates only) |
| 137 | proof_touch_account_preserves_inv | kani.rs:7267 | `Part3c.touch_account_frame`, `touch_account_conservation`, `touch_account_aggregates` | proven | |pos| ≤ 500, |ΔF| ≤ 10⁵ | slot in slab; `pnl_pos_tot ≤ 2¹²⁷` (aggregates only) |
| 138 | proof_touch_account_full_preserves_inv | kani.rs:7327 | — | open | | |
| 139 | proof_settle_loss_only_preserves_inv | kani.rs:7391 | `Part3d.settle_loss_only_inv` | proven | capital < 5·10⁴, loss ≤ 10⁵ | WF widths (`c_tot`, `pnl_pos_tot` ≤ u128::MAX, pnl ≥ i128::MIN); slot in slab |
| 140 | proof_accrue_funding_preserves_inv | kani.rs:7454 | `Part3c.accrue_funding_preserves` | proven | all bounds | none |
| 141 | proof_init_in_place_satisfies_inv | kani.rs:7518 | `Part3.new_inv`, `Part3.new_freeListOK` | proven (accounting, aggregates, free list) | `test_params()`, `MAX_ACCOUNTS = 4` | `new` accepts the params; `1 ≤ MAX_ACCOUNTS < u16::MAX` (slot `u16::MAX` is the sentinel) |
| 142 | proof_set_pnl_preserves_conservation | kani.rs:7544 | `Part3.set_pnl_frame`, `set_pnl_conservation` | proven | |pnl| < 5·10⁴ | none |
| 143 | proof_set_capital_decrease_preserves_conservation | kani.rs:7600 | `Part3.set_capital_decrease_conservation` | proven | capital < 5·10⁴ | `new ≤ old` (the harness's case) |
| 144 | proof_set_capital_aggregate_correct | kani.rs:7630 | `Part3.set_capital_c_tot_delta` | proven | capital < 5·10⁴ | exact aggregates, slot used; increase does not overflow |
| 145 | proof_lifecycle_trade_then_touch_full_conservation | kani.rs:7682 | — | open | | |
| 146 | proof_lifecycle_trade_crash_settle_loss_conservation | kani.rs:7754 | — | open | | |
| 147 | proof_lifecycle_trade_warmup_withdraw_topup_conservation | kani.rs:7813 | — | open | | |

Totals: 49 harnesses; proven 27 (7 by reusing sibling theorems); false beyond Kani bounds 1
(107: its slack bound needs the products to fit `u128`; both halves are proven with that
hypothesis); vacuous 1 (116); open 20.

## Open

- **O1 `set_pnl` saturation.** `set_pnl_aggregates` needs `pnl_pos_tot + max(new, 0) ≤ u128::MAX`.
  Without it the statement is false: Rust adds the new positive part with a saturating add
  BEFORE subtracting the old one, so once the true Σ max(pnl,0) exceeds `u128::MAX` (three
  accounts near `i128::MAX`), `pnl_pos_tot` drifts from the saturating sum Kani's
  `inv_aggregates` uses. This needs total positive PnL > 3.4·10³⁸, so it does not happen in
  practice; the theorems keep the bound as an explicit hypothesis (`pnl_pos_tot ≤ 2¹²⁷` in
  136/137).
- **O2 `recompute_aggregates` (134).** Needs `used_indices M e.used = usedSlots M e` (the bitmap
  word loop visits exactly the used slots, in order). Not yet proven in wt/g; stuck there.
- **138 `touch_account_full`.** Planned as a chain of wt/i's `ConsAt` step lemmas (funding,
  mark, slope, maintenance fee, `settleLossCore`, `warmupConvertCore`, fee sweep) plus
  `posPart pnl ≤ pnl_pos_tot` carried through each `set_pnl` (true without an overflow bound,
  since both PnLs are `i128`). Not finished: wt/i was still refactoring the fee step
  (`maintenanceFeeCharge`) during the time box.
- 99, 100, 102, 117–119, 145–147 (trade fills and multi-step lifecycles), 108, 111,
  120–126: not attempted in the time box. 106's payout equality is true by definition in
  the model; its intended meaning (pro-rata payout) fails, see F1.

## Axioms (`#print axioms`)

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]` (Lean core);
`set_pnl_frame`, `set_pnl_conservation`, `zero_price_invalid` and `accrue_funding_shape` depend
on none. No `sorry`, `native_decide`, `bv_decide` or custom axiom.

## Differences found (Rust vs Kani statements and comments)

- **F1 (harnesses 106, 107).** `effective_pos_pnl` (`colada.rs:981`) and the warmup conversion
  (`colada.rs:3534`) compute `mul_u128(x, h_num) / h_den` with a SATURATING product. Once
  `x · h_num > u128::MAX` the payout collapses: vault 10¹⁹ (fits in an SPL `u64`), one account
  with PnL 4·10¹⁹ is owed 10¹⁹ and is paid 8 507 059 173 023 461 586 (`#eval` on the model).
  Kani bounded every value to ≤ 2000, and 106 copies the same saturating formula into its
  expected value, so neither harness can see it. Safety is unaffected (payouts only shrink; total
  payouts ≤ surplus is proven for every value), but the winner loses the difference.
- **F2 (harness 116).** The harness comment says `execute_trade` "mutates state (funding/mark
  settlement) before discovering the matcher is bad". In the Rust (`colada.rs:2988–3078`) the
  matcher output is validated BEFORE any settlement; the only write before the error is
  `current_slot`, which no invariant reads. The harness is true for a trivial reason.
- **F3 (harness 135).** The negative harness assumes only `new_pnl ≠ initial_pnl`; the invariant
  breaks exactly when the POSITIVE part changes (`direct_pnl_write_keeps_aggregates_iff`); two
  different losses keep it.
- **F5 (harness 141).** The free list uses `u16::MAX` as its sentinel, so it needs
  `MAX_ACCOUNTS < 65535`; the crate only asserts `MAX_ACCOUNTS.is_power_of_two()`
  (`colada.rs:41`). With 65536 the last slot would never be handed out. The shipped sizes
  (4/64/4096) are fine.
- **F4.** Kani's `conservation_fast_no_funding`/`inv_accounting` use `signed_residual`, whose
  obligations sum saturates: with `vault = u128::MAX` and `c_tot + insurance > u128::MAX` it
  reports "solvent". The Lean `Conservation` is the exact inequality.
