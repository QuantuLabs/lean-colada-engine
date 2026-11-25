# Scope FC: `percolator/tests/kani.rs` harnesses 66, 67, 69, 70, 71, 72, 73, 75 (final round)

Rust: `colada-engine/percolator` at commit 5a45cbd. Lean: `ColadaEngine/Percolator/Kani/FinalFC.lean`
(harness 75), `ColadaEngine/Percolator/Kani/FinalFCGc.lean` (harnesses 69, 70, 71, 73) and
`ColadaEngine/Percolator/Kani/FinalFCGc2.lean` (harness 70, `valid_state`) and `ColadaEngine/Percolator/Kani/FinalFCCrank.lean` (harness 72,
intermediate lemma; imports `Kani/Part2Q2b.lean` for `OkPost_bind'`, `OkPost_ite'`,
`OkPost_strict_chkU`), namespace
`ColadaEngine.Percolator`. They import `Kani/Part2.lean` (and `Kani/Part1P2d.lean` for
`Structural`, `ResOK`) and reuse their lemmas
(`withdraw_ok`'s model `withdraw`/`withdrawCommit`, `withdrawImOk`, `gc_visit_not_queued`,
`fee_ok_keeps`, `keepsValueFields`) and those of `Proofs/Accounts.lean` (`is_used_clear_used`,
`is_used_congr`, `is_used_iff`, `testBit_u64_bit`, `acct_setAcct_ne`, `settle_best_effort_frame`,
`garbage_collect_dust_cursor`). Every theorem is about the model the trace replay runs
(`Vault.lean` `withdraw`; `Fees.lean` `gc_visit`, `gc_scan`, `garbage_collect_dust`), for every
`MAX_ACCOUNTS > 0` and every value.

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `withdraw` (colada.rs:2747) | `withdraw`, `withdrawCommit` (Vault.lean) | `withdraw_below_im_undercollateralized` (FinalFC) | proven | 75 (the exact error variant; the refusal itself was `withdraw_rejects_below_initial_margin`) |
| `garbage_collect_dust` (colada.rs:1568), one visit (colada.rs:1578–1634) | `gc_visit`, `gc_snap_and_writeoff` (Fees.lean) | `charge_fee_frame`, `settle_be_current_slot`, `gc_snap_frame`, `gc_visit_frame`, `gc_visit_cases`, `gc_visit_capital_current`, `gc_visit_holds`, `gc_visit_ready`, `gc_visit_ready_frame` (FinalFCGc) | proven | 69, 70, 71, 73 (building blocks) |
| scan loop of `garbage_collect_dust` | `gc_scan` (Fees.lean) | `gc_scan_append`, `gc_scan_queue_len`, `gc_scan_mem`, `gc_scan_used_lt`, `gc_scan_holds`, `gc_scan_ready` (FinalFCGc) | proven | 69, 70, 71, 73 (building blocks) |
| `free_slot` (colada.rs:1546) over the queue | `free_slot` (Fees.lean) | `free_fold_used` (FinalFCGc) | proven | 69, 70, 73 |
| `garbage_collect_dust` (colada.rs:1568) | `garbage_collect_dust` (Fees.lean) | `gc_used_after`, `gc_never_frees_value`, `gc_frees_ready_dust` (FinalFCGc) | proven | 69, 71, 73 (all assertions); 70 (`closed > 0`) |
| `keeper_crank` loop body (colada.rs:1773–1858) | `crank_visit` (Crank.lean) | `crank_visit_keeps` (FinalFCCrank) | proven (intermediate) | 72 (piece (1) below) |
| Kani `valid_state` (kani.rs:187) through `garbage_collect_dust` | `KaniValid`, `KaniValidNoGc` (FinalFCGc2) | `charge_fee_structural`, `gc_visit_structural`, `gc_scan_structural`, `acct_setAcct_cases`, `acct_set_pnl_cases`, `resOK_snap`, `resOK_gc_visit`, `gc_scan_resOK`, `clear_used_testBit`, `u16_sat_sub_one_le`, `free_slot_validNoGc`, `free_fold_validNoGc`, `gc_keeps_kani_valid` (FinalFCGc2) | proven | 70 |

## Harnesses

| # | Harness | kani.rs line | Lean theorem(s) | Status | Assumptions dropped | Preconditions kept (where the harness supplies them) |
|---|---|---|---|---|---|---|
| 66 | `proof_liq_partial_3_routing_is_complete_via_conservation_and_n1` | kani.rs:3273 | unchanged: `liquidate_at_oracle_n1`, `liquidate_at_oracle_no_dust`, `liquidate_at_oracle_partial_above_mm` (Part2Q5) | partly proven | – | conservation half open (see Open) |
| 67 | `proof_liq_partial_4_conservation_preservation` | kani.rs:3355 | – | open | – | see Open |
| 69 | `gc_never_frees_account_with_positive_value` | kani.rs:3459 | `gc_never_frees_value` (positive slot still used), `gc_frees_ready_dust` (`closed > 0`) | proven for every value | capital < 1000, pnl < 100, two accounts, funding index 0 | `MAX_ACCOUNTS > 0`, bitmap of declared length (`RiskEngine.WF`); harness setting: maintenance-fee clock of both slots current (`current_slot = last_fee_slot = 0`, `add_user` sets `last_fee_slot := current_slot`, colada.rs:1104), dust slot at scan offset 1 < 32 from `gc_cursor = 0` |
| 70 | `fast_valid_preserved_by_garbage_collect_dust` | kani.rs:3516 | `gc_frees_ready_dust` (`closed > 0`), `gc_keeps_kani_valid` (`valid_state` after; reuses `garbage_collect_dust_cursor`) | proven for every value | one account | `MAX_ACCOUNTS` a power of two (`colada.rs:41`) and ≤ `u16::MAX` (the `as u16` of `valid_state`); bitmap of declared length (`RiskEngine.WF`); `valid_state` before (the harness's `kani::assume`); harness setting for `closed > 0`: fee clock current, dust slot at scan offset 0 |
| 71 | `gc_respects_full_dust_predicate` | kani.rs:3551 | `gc_never_frees_value` | proven for every value | reserved < 1000, abs(pos) < 1000, pnl < 1000, one account | `MAX_ACCOUNTS > 0`, bitmap of declared length |
| 72 | `crank_bounds_respected` | kani.rs:3614 | `keeper_crank_liq_budget`, `keeper_crank_gc_budget`, `keeper_crank_last_cursor`, `keeper_crank_sweep_stamp` (unchanged); new intermediate `crank_visit_keeps` | partly proven | – | cursor advance and single-account `sweep_complete` open (see Open) |
| 73 | `gc_frees_only_true_dust` | kani.rs:3674 | `gc_frees_ready_dust` (dust slot freed, `closed ≥ 1`), `gc_never_frees_value` (reserved and positive-PnL slots kept) | proven for every value | three concrete accounts | `MAX_ACCOUNTS > 0`, bitmap of declared length; harness setting: fee clock current, dust slot at scan offset 0 |
| 75 | `withdrawal_rejects_if_below_initial_margin_at_oracle` | kani.rs:3801 | `withdraw_below_im_undercollateralized` | proven for every value | capital 15 000, position 100 000 @ 1.0, amount 6 000 | the checks `withdraw` makes before the margin test pass (clock, oracle range, crank freshness, sweep recency, used slot, settlement, capital ≥ amount): in the harness all hold (slot 0, fresh engine, oracle 1 000 000, capital 15 000 ≥ 6 000) |

## Open

- **66 (conservation half), 67.** Statement needed: `check_conservation M e o = true →
  liquidate_at_oracle … = .ok (e', true) → check_conservation M e' o = true`. The existing
  `close_core_cons`, `slice_core_cons`, `charge_liq_fee_cons` (Proofs/Keeper.lean) prove only the
  `Cons` inequality `c_tot + insurance ≤ vault`; `check_conservation` (Utilities.lean:291) also
  demands `c_tot`/`pnl_pos_tot` equal their sums and the vault-vs-(capital + insurance + settled
  and marked PnL) bound within `MAX_ROUNDING_SLACK`, a fold over every used slot with funding
  settlement. Stuck at: relating the liquidated slot's realized mark PnL (written into `pnl` by
  the close) to the dropped mark term of the fold, and the counterparty's unchanged mark term. Not
  attempted in this round beyond reading the pieces.
- **72 (cursor advances or sweep completes; `sweep_complete` with one account).** Statement tried:
  `(keeper_crank M u now o r ap).exec e = (.ok out, e') → e'.crank_cursor ≠ e.crank_cursor ∨
  out.sweep_complete` (with `MaxAccountsOk M`, `e.sweep_start_idx < M`). The loop argument is
  available (`crank_loop_orbit`, `orbit_exactly_once`: `M` iterations reach every slot, so the
  `idx' = sweep_start_idx` test fires before `slots_scanned` reaches `M`; a budget exit leaves
  `idx = (cursor + n) mod M` with `0 < n < M`). Pieces: (1) `crank_visit` returns the loop
  record with `idx` and `slots_scanned` unchanged and one more processed account: proven,
  `crank_visit_keeps`; (2), missing: `crank_visit` never writes `sweep_start_idx` (a state frame through `fee_best_effortM`,
  `touch_account`, `settle_warmup_to_capital_for_crank`, `liquidate_at_oracle`,
  `touch_account_for_liquidation`, `oracle_close_position_core`,
  `touch_account_for_force_realize`); no such frame exists on main. The single-account
  non-vacuity (`sweep_complete` holds) needs (2) as well.

## Axioms

`#print axioms` (scratch file under the lane's TMPDIR):

| Theorem | Axioms |
|---|---|
| `withdraw_below_im_undercollateralized` | `propext`, `Classical.choice`, `Quot.sound` |
| `gc_used_after` | `propext`, `Classical.choice`, `Quot.sound` |
| `gc_never_frees_value` | `propext`, `Classical.choice`, `Quot.sound` |
| `gc_frees_ready_dust` | `propext`, `Classical.choice`, `Quot.sound` |
| `gc_keeps_kani_valid` | `propext`, `Classical.choice`, `Quot.sound` |
| `crank_visit_keeps` | `propext`, `Quot.sound` |

No `sorry`, `native_decide`, `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- Harness 69 states "GC never frees an account with positive value (capital > 0 or pnl > 0)".
  For positive PnL, a position or reserved PnL this holds in every state (`gc_never_frees_value`,
  first disjunct of `GcHoldsValue`). For capital it holds only when no maintenance fee is charged at
  the visit (the fee clock is current): the scan settles the fee first (colada.rs:1598, by design: "so accounts with tiny capital get drained in THIS sweep") and a slot
  whose capital the fee consumes entirely is then empty. The harness's setting has the clock
  current, so its assertion is proven as stated; the general statement carries the clock condition.
- `gc_never_frees_value` and `gc_frees_ready_dust` are about the final bitmap
  (`is_used` after the call), which the per-slot decisions of earlier rounds did not reach.
