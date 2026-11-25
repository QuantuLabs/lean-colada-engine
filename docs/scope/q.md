# Scope Q: `percolator/tests/kani.rs` harnesses 50–98, for every state and every value

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Lean:
`ColadaEngine/Percolator/Kani/Part2.lean`. Every theorem is about the executable model the
differential test runs (`close_account`, `withdraw`, `execute_trade`, `top_up_insurance_fund`,
`settle_warmup_to_capital`, `gc_visit`, ...), for every engine state, every `MAX_ACCOUNTS` and
every value. Kani proved these harnesses only at `MAX_ACCOUNTS = 4` on hand-built states and
narrow ranges.

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `execute_trade` (colada.rs:2978) | `execute_trade` (Trading.lean) | `execute_trade_stale_crank` | proven | 50 |
| `close_account` (colada.rs:1489) | `close_account` (Fees.lean), for every `touch_account_full` | `close_account_ok`, `close_account_rejects_positive_pnl`, `close_account_rejects_negative_pnl`, `close_account_prefix`, `close_account_conservation`, `close_account_free_head` | proven | 51, 52, 85, 92 (53: see Open) |
| `set_risk_reduction_threshold` (colada.rs:1468) | `set_risk_reduction_threshold` (Fees.lean) | `set_risk_reduction_threshold_frame`, `set_risk_reduction_threshold_wf` | proven | 54 |
| `withdraw` (colada.rs:2747) | `withdraw` (Vault.lean) | `withdraw_ok`, `withdraw_rejects_below_initial_margin` | proven | 74, 75 |
| `settle_warmup_to_capital` (colada.rs:3490), loss half 3462–3478 | `settle_warmup_to_capital`, `settleLossCore` (Trading.lean) | `settleLossCore_negative`, `settleLossCore_nonneg`, `settle_warmup_to_capital_negative` | proven | 88 (N1 + non-vacuity part) |
| `top_up_insurance_fund` (colada.rs:3573) | `top_up_insurance_fund` (Vault.lean) | `top_up_insurance_fund_ok`, `top_up_insurance_fund_frame`, `top_up_insurance_fund_conservation` | proven | 93 |
| `garbage_collect_dust` scan body (colada.rs:1578–1634) | `gc_visit` (Fees.lean) | `gc_visit_not_queued`, `gc_visit_queued` (the slab-invariant proof of the whole call is wt/g's `garbage_collect_dust_inv`) | proven | 69, 71, 73 (decision level) |
| maintenance-fee charge (colada.rs:1208–1240, 1255) | `charge_maintenance_fee`, `settle_maintenance_fee_best_effort_for_crank` (Fees.lean) | `charge_maintenance_fee_keeps`, `fee_ok_keeps` | proven | helper for 69/71/73 |
| `set_capital` (colada.rs:909) | `set_capital` (Aggregates.lean) | `set_capital_zero_c_tot` | proven | helper for 51/52 |

## Harnesses

Number | name | Rust line | Lean theorem | status | assumptions dropped | assumptions kept

| # | Harness | Rust | Lean theorem | Status | Assumptions dropped | Assumptions kept |
|---|---|---|---|---|---|---|
| 50 | `proof_stale_crank_blocks_execute_trade` | kani.rs:2489 | `execute_trade_stale_crank` | proven | stale_slot range, the concrete engine/accounts/deposits, crank slot 100 and window 50 | none |
| 51 | `proof_close_account_rejects_positive_pnl` | kani.rs:2515 | `close_account_rejects_positive_pnl`, `close_account_ok` | proven | slope 0, current_slot 0, pnl 1000, capital 7000; holds for every settlement function | the earlier checks pass (clock monotonic, slot used, `touch_account_full` Ok, position flat): they are the checks `close_account` makes before the PnL test |
| 52 | `proof_close_account_includes_warmed_pnl` | kani.rs:2543 | `close_account_ok` | proven (payout = settled capital; the warmup part is `touch_account_full`'s) | all concrete values | none |
| 53 | `proof_close_account_negative_pnl_written_off` | kani.rs:2593 | `close_account_rejects_negative_pnl` | open (depends on `touch_account_full`) | – | flat settled account; the `Ok(0)` of the harness needs the settlement to write the loss off first (see Differences) |
| 54 | `proof_set_risk_reduction_threshold_updates` | kani.rs:2624 | `set_risk_reduction_threshold_frame`, `set_risk_reduction_threshold_wf` | proven (trivially true by construction: a field store) | `new_threshold < u128::MAX/2` | `InU 128 t` (the `u128` argument type), only for `_wf` |
| 55 | `proof_trading_credits_fee_to_user` | kani.rs:2647 | – | open | – | – |
| 56 | `proof_keeper_crank_charges_elapsed_slots_without_forgiveness` | kani.rs:2696 | – | open | – | – |
| 57 | `proof_net_extraction_bounded_with_fee_credits` | kani.rs:2760 | – | open | – | – |
| 58 | `proof_lq1_liquidation_reduces_oi_and_enforces_safety` | kani.rs:2840 | – | open | – | – |
| 59 | `proof_lq2_liquidation_preserves_conservation` | kani.rs:2909 | – | open | – | – |
| 60 | `proof_lq3a_profit_routes_through_adl` | kani.rs:2964 | – | open | – | – |
| 61 | `proof_lq4_liquidation_fee_paid_to_insurance` | kani.rs:3037 | – | open | – | – |
| 62 | `proof_keeper_crank_best_effort_liquidation` | kani.rs:3093 | – | open | – | – |
| 63 | `proof_lq6_n1_boundary_after_liquidation` | kani.rs:3124 | – | open | – | – |
| 64 | `proof_liq_partial_1_safety_after_liquidation` | kani.rs:3173 | – | open | – | – |
| 65 | `proof_liq_partial_2_dust_elimination` | kani.rs:3218 | – | open | – | – |
| 66 | `proof_liq_partial_3_routing_is_complete_via_conservation_and_n1` | kani.rs:3270 | – | open | – | – |
| 67 | `proof_liq_partial_4_conservation_preservation` | kani.rs:3352 | – | open | – | – |
| 68 | `proof_liq_partial_deterministic_reaches_target_or_full_close` | kani.rs:3403 | – | open | – | – |
| 69 | `gc_never_frees_account_with_positive_value` | kani.rs:3456 | `gc_visit_not_queued`; final state: `gc_scan_spec`/`garbage_collect_dust_inv` (wt/g) | proven at the per-slot decision: a slot holding a position, reserved PnL or positive PnL is never queued; open: the non-vacuity half (the dust slot IS freed) | capital < 1000, pnl < 100, two accounts, funding index 0 | none |
| 70 | `fast_valid_preserved_by_garbage_collect_dust` | kani.rs:3513 | – | open | – | – |
| 71 | `gc_respects_full_dust_predicate` | kani.rs:3548 | `gc_visit_queued` | proven at the per-slot decision (dust predicate holds after the fee charge) | all concrete values | none |
| 72 | `crank_bounds_respected` | kani.rs:3611 | – | open | – | – |
| 73 | `gc_frees_only_true_dust` | kani.rs:3671 | `gc_visit_not_queued`, `gc_visit_queued` | proven at the per-slot decision; open: the dust slot IS freed | all concrete values | none |
| 74 | `withdrawal_maintains_margin_above_maintenance` | kani.rs:3731 | `withdraw_ok` | proven | capital 5k–50k, |pos| 500–5k, prices 0.8–1.2e6, amount ≤ capital/2; the non-vacuity case is not restated | none |
| 75 | `withdrawal_rejects_if_below_initial_margin_at_oracle` | kani.rs:3798 | `withdraw_rejects_below_initial_margin` | proven (refusal; the exact error variant is open) | the concrete 15 000 / 100 000 @ 1.0 / 6 000 scenario | clock monotonic and `touch_account_full` Ok (deterministic, so they fix the inspected state); position ≠ 0 |
| 76 | `proof_inv_holds_for_new_engine` | kani.rs:3828 | – | open | – | – |
| 77 | `proof_inv_preserved_by_add_user` | kani.rs:3854 | `add_account_inv` (wt/g, `SlabInv`), `add_user_conservation` (wt/g) | partial: slab invariant (aggregates, conservation, free list, sizes) settled by the sibling theorem; per-account part (PA1/PA2) not restated | – | `SlabInv` before, `M ≤ u16::MAX` (wt/g) |
| 78 | `proof_inv_preserved_by_add_lp` | kani.rs:3884 | `add_account_inv` (wt/g, `SlabInv`), `add_lp_conservation` (wt/g) | partial: as 77 | – | as 77 |
| 79 | `proof_execute_trade_preserves_inv` | kani.rs:3917 | – | open | – | – |
| 80 | `proof_execute_trade_conservation` | kani.rs:3983 | – | open | – | – |
| 81 | `proof_execute_trade_margin_enforcement` | kani.rs:4033 | – | open | – | – |
| 82 | `proof_deposit_preserves_inv` | kani.rs:4100 | `deposit_vault`, `deposit_consAt` (wt/i) | partial: vault + amount and per-account conservation settled by the sibling theorems; `canonical_inv` not restated here | – | – |
| 83 | `proof_withdraw_preserves_inv` | kani.rs:4137 | – | open | – | – |
| 84 | `proof_add_user_structural_integrity` | kani.rs:4181 | `add_account_inv` (wt/g) | partial: slab invariant and the new slot used; `num_used + 1` follows from `AggregatesExact` (`num_used = |usedSlots|`); the `free_head` advance is not restated | – | as 77 |
| 85 | `proof_close_account_structural_integrity` | kani.rs:4220 | `close_account_free_head` (this scope) + `close_account_spec` (wt/g: slab invariant kept, slot unused afterwards) | proven, conditional on the settlement preserving the invariant (wt/g's hypothesis); `num_used` drop is stated relative to the settled state | capital 0, pnl 0, the concrete engine and slots | `touch_account_full` preserves `SlabInv` and keeps the slot used (wt/g), `M ≤ u16::MAX` |
| 86 | `proof_liquidate_preserves_inv` | kani.rs:4279 | – | open | – | – |
| 87 | `proof_settle_warmup_preserves_inv` | kani.rs:4325 | – | open | – | – |
| 88 | `proof_settle_warmup_negative_pnl_immediate` | kani.rs:4368 | `settleLossCore_negative`, `settle_warmup_to_capital_negative`, `settleLossCore_nonneg` | proven (N1 + strict capital decrease; INV part open) | capital 5000, pnl −2000, `canonical_inv` | slot index inside the slab (`is_used` ⇒ `idx < MAX_ACCOUNTS = accounts.size` under `RiskEngine.WF`), `I128_MIN ≤ pnl` (the `I128` field width, `Account.WF`), pnl < 0 (the case the harness tests) |
| 89 | `proof_keeper_crank_preserves_inv` | kani.rs:4413 | – | open | – | – |
| 90 | `proof_gc_dust_preserves_inv` | kani.rs:4453 | `garbage_collect_dust_inv` (wt/g, `Percolator/Proofs/Accounts.lean`) | settled by the sibling theorem (`SlabInv`); open: per-account part of `canonical_inv` (PA1/PA2) and `freed > 0 → num_used decreases` | one dust account, `MAX_ACCOUNTS = 4` | see wt/g's statement |
| 91 | `proof_gc_dust_structural_integrity` | kani.rs:4489 | `garbage_collect_dust_inv` (wt/g) | settled by the sibling theorem for S1–S3 and sizes; S0 (`params.max_accounts`) not restated (GC never writes `params`) | as 90 | as 90 |
| 92 | `proof_close_account_preserves_inv` | kani.rs:4518 | `close_account_conservation` (this scope); `close_account_spec` (wt/g, `SlabInv`) | proven, conditional on the settlement (`touch_account_full`) preserving the invariant | all concrete values | the settled state is conserved, in `u128`, and the closed slot's capital is part of `c_tot` |
| 93 | `proof_top_up_insurance_preserves_inv` | kani.rs:4564 | `top_up_insurance_fund_frame`, `top_up_insurance_fund_conservation`, `top_up_insurance_fund_ok` | proven (frame: only vault and insurance balance move; conservation preserved; so every part of `canonical_inv` is preserved) | all concrete values, `canonical_inv` assumed | `Conservation e` (the invariant itself) |
| 94 | `proof_sequence_deposit_trade_liquidate` | kani.rs:4611 | – | open | – | – |
| 95 | `proof_sequence_deposit_crank_withdraw` | kani.rs:4646 | – | open | – | – |
| 96 | `proof_trade_creates_funding_settled_positions` | kani.rs:4696 | – | open | – | – |
| 97 | `proof_crank_with_funding_preserves_inv` | kani.rs:4752 | – | open | – | – |
| 98 | `proof_variation_margin_no_pnl_teleport` | kani.rs:4820 | – | open | – | – |

## Open

- **Not started** in the time box: 55–68, 70, 72, 76, 79–81, 83, 86, 87, 89, 94–98 (77, 78, 82, 84 are covered only by sibling theorems):
  trading fee credits, crank fee charging, net extraction, the liquidation family (`lq1`–`lq6`,
  `liq_partial_*`), `canonical_inv` preservation for every operation, sequences, funding.
  They need a Lean statement of `canonical_inv` over the merged model first (the aggregates
  part exists in `Percolator/Proofs/Accounts.lean`, `AggregatesExact`; the conservation part
  `vault ≥ c_tot + insurance` and the N1 boundary are not yet stated for all operations).
- **53** `proof_close_account_negative_pnl_written_off`: the `Ok(0)` holds only through the
  settlement. Statement tried: `close_account M (Local.touch_account_full M) e idx 0 p = .ok (e', 0)`
  for a flat account with `pnl < 0`, `capital = 0`. `close_account` itself refuses a settled
  negative PnL (`close_account_rejects_negative_pnl`), so the proof needs "after
  `Local.touch_account_full` the PnL is ≥ 0", i.e. `settleLossCore` inside `touch_account_full`
  (`settleLossCore_negative` gives it for the loss step; the funding and mark steps that follow
  it in `touch_account_full` were not traced).
- **69 / 71 / 73, final state and non-vacuity**: the decision is proven per slot here; that the
  freed slots are still dust when freed is inside wt/g's `gc_scan_spec`/`garbage_collect_dust_inv`
  (a full proof of this was also written in this scope, then dropped in favour of wt/g's when it
  landed: same statement). Open: that the dust slot IS freed (the cursor window of `min(256, M)`
  slots covers it and fewer than 32 earlier slots were queued).
- **90, rest of `canonical_inv`**: the per-account part (PA1 `reserved_pnl ≤ max(pnl, 0)`, PA2 no
  `i128::MIN`) and the `freed > 0 → num_used_accounts` decreases assertion.
- **75, error variant**: proven that the withdrawal is refused; not proven that the error is
  exactly `Undercollateralized` (needs the forward evaluation of `withdraw` through the earlier
  checks; the do-block's join points make `dsimp` exceed its step budget, so the proofs walk it
  with `change (if _ then _ else _)` + `split`).
- **88, INV part**: `canonical_inv` after `settle_warmup_to_capital` (wt/i's
  `settleLossCore_consAt` already covers the per-account conservation part).

## Axioms

`#print axioms` for every theorem in `Part2.lean` (no `bv_decide`, no `native_decide`):

| Theorem | Axioms |
|---|---|
| `set_risk_reduction_threshold_frame` | none |
| `set_risk_reduction_threshold_wf` | none |
| `execute_trade_stale_crank` | propext |
| `close_account_ok` | propext, Classical.choice, Quot.sound |
| `close_account_rejects_positive_pnl` | propext |
| `close_account_rejects_negative_pnl` | propext, Quot.sound |
| `top_up_insurance_fund_ok` | propext, Quot.sound |
| `withdraw_ok` | propext, Classical.choice, Quot.sound |
| `withdraw_rejects_below_initial_margin` | propext, Classical.choice, Quot.sound |
| `set_capital_zero_c_tot` | propext, Quot.sound |
| `settleLossCore_negative` | propext, Classical.choice, Quot.sound |
| `settleLossCore_nonneg` | none |
| `settle_warmup_to_capital_negative` | propext, Classical.choice, Quot.sound |
| `charge_maintenance_fee_keeps` | propext |
| `fee_ok_keeps` | propext |
| `gc_visit_not_queued` | propext, Classical.choice, Quot.sound |
| `gc_visit_queued` | propext, Classical.choice, Quot.sound |
| `top_up_insurance_fund_frame` | propext, Quot.sound |
| `top_up_insurance_fund_conservation` | propext, Quot.sound |
| `close_account_conservation` | propext, Classical.choice, Quot.sound |
| `close_account_free_head` | propext |

## Differences found between the Rust and the earlier draft or the Kani statements

- **Harness 53 is about `touch_account_full`, not `close_account`.** `close_account` refuses a
  settled negative PnL with `Undercollateralized` (colada.rs:1489 path, model `close_account`);
  the harness's `Ok(0)` comes entirely from the settlement writing the loss off first. A future
  settlement path that skipped `settleLossCore` would turn that harness red with no change to
  `close_account`.
- **Harness 54 is true by construction** (it stores a field and reads it back); the useful
  statement is the frame (`set_risk_reduction_threshold_frame`: nothing else moves).
- **Harness 74's maintenance-margin assertion holds because `withdraw` re-checks after the
  commit** (colada.rs, the post-`set_capital` check); `withdraw_ok` proves no success path skips
  it, for every value, and adds what Kani did not assert: payout ≤ settled capital, vault falls by
  exactly `amount` (saturating), initial margin met before the commit.
- **`settleLossCore` at `pnl = i128::MIN` with capital ≥ 2^127**: `pay = 2^127` and
  `pay as i128` wraps to `−2^127`, so `pnl + (pay as i128)` saturates to `i128::MIN` instead of
  reaching 0; the following write-off still sets PnL to 0. Outcome identical (PnL 0, capital
  −2^127), so harmless, but the intermediate `set_pnl` moves `pnl_pos_tot` by nothing and the
  booked "payment" is negative. Kani never reaches it (pnl = −2000).
- **Garbage collection charges fees before testing dust**: a slot with capital > 0 whose fee debt
  consumes all of it is freed in the same call (the capital went to insurance as fees). Harness
  69's "never frees an account with positive value" is therefore true only for value that is not
  owed as fees; positions, reserved PnL and positive PnL are never touched by the charge
  (`fee_ok_keeps`), so those slots are never freed (`gc_visit_not_queued`).
