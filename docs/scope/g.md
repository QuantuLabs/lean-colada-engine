# Scope G — Percolator engine state, accounts and fees (`colada.rs:1–1648`)

Rust source: `percolator/src/colada.rs` lines 1–1648 (crate commit 5a45cbd).
Lean files: `ColadaEngine/Percolator/{Arith,Types,Bitmap,Aggregates,Accounts,Fees}.lean`,
proofs in `ColadaEngine/Percolator/Proofs/Accounts.lean`.

Modelling conventions:

- `MAX_ACCOUNTS` is a parameter `M` (4 under `kani`, 64 under `feature = "test"`, 4096 in
  production; `Build.maxAccounts`).
- Integers are `Nat`/`Int` with explicit width helpers (`Arith.lean`). `overflow-checks = true`
  is set in the release profile, so plain `+ - *` on primitives panic (`*_strict` → `Option`).
  The `U128`/`I128` wrapper operators saturate. `as` casts wrap. `i128` division truncates.
- A Rust panic (`assert!`, out-of-range index) is `none` / `Option`.
- An error that the caller swallows, after the function has already mutated state, is
  modelled with `StResult α := RiskEngine × Result α`, which keeps the state reached.
- Functions outside this range (`touch_account`, `settle_mark_to_oracle`,
  `update_warmup_slope`, `settle_warmup_to_capital`, `touch_account_full`,
  `is_above_maintenance_margin_mtm`) are function parameters.
- Name clash: `Percolator.U128_MAX` / `Percolator.U64_MAX` duplicate names from
  `ColadaEngine/Spec/Basic.lean`. Tactics must use the qualified name.

## Coverage

The table has one row per hit of `grep -nE "fn |const |struct |enum |trait "` over lines 1–1648:
83 hits, 82 items. Line 731 is a doc comment that contains the word "struct ". Every item is
modelled.

| Rust line | Item | Lean name | Status |
|---|---|---|---|
| 28 | `const MAX_ACCOUNTS = 4` (`cfg(kani)`) | `MAX_ACCOUNTS_KANI`, `Build.kani` | constant |
| 31 | `const MAX_ACCOUNTS = 64` (`feature="test"`) | `MAX_ACCOUNTS_TEST`, `Build.test` | constant |
| 34 | `const MAX_ACCOUNTS = 4096` | `MAX_ACCOUNTS_PROD`, `Build.prod` | constant |
| 37 | `const BITMAP_WORDS` | `BITMAP_WORDS M` | constant |
| 38 | `const MAX_ROUNDING_SLACK` | `MAX_ROUNDING_SLACK M` | constant |
| 40 | `const ACCOUNT_IDX_MASK` | `ACCOUNT_IDX_MASK M` | constant |
| 41 | `const _ = assert!(is_power_of_two)` | `MaxAccountsOk M` | hypothesis of `garbage_collect_dust_inv` |
| 45 | `ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT` | same | constant |
| 49 | `GC_CLOSE_BUDGET` | same | constant |
| 53 | `ACCOUNTS_PER_CRANK` | same | constant |
| 57 | `LIQ_BUDGET_PER_CRANK` | same | constant |
| 61 | `FORCE_REALIZE_BUDGET_PER_CRANK` | same | constant |
| 65 | `MAX_ORACLE_PRICE` | same | constant |
| 70 | `MAX_POSITION_ABS` | same | constant |
| 84 | `enum AccountKind` | `AccountKind` | type |
| 91 | `AccountKind::as_u8` | `AccountKind.as_u8` | modelled |
| 107 | `struct Account` | `Account`, `Account.WF` | type (15 fields, Rust order) |
| 180 | `Account::is_lp` | `Account.is_lp` | modelled |
| 185 | `Account::is_user` | `Account.is_user` | modelled |
| 190 | `Account::has_valid_kind` | `Account.has_valid_kind` | modelled |
| 196 | `empty_account` | `empty_account` | modelled |
| 219 | `struct InsuranceFund` | `InsuranceFund`, `.WF` | type |
| 229 | `struct ClosedOutcome` | `ClosedOutcome`, `.WF` | type |
| 245 | `struct RiskParams` | `RiskParams`, `.WF` | type (15 fields) |
| 313 | `struct RiskEngine` | `RiskEngine`, `RiskEngine.WF M` | type (31 fields) |
| 439 | `enum RiskError` | `RiskError` (10 variants) | type |
| 475 | `struct CrankOutcome` | `CrankOutcome`, `.WF` | type |
| 507 | `add_u128` | `add_u128` | modelled |
| 512 | `sub_u128` | `sub_u128` | modelled |
| 517 | `mul_u128` | `mul_u128` | modelled, `mul_u128_le` |
| 522 | `div_u128` | `div_u128` | modelled |
| 531 | `clamp_pos_i128` | `clamp_pos_i128` | modelled |
| 541 | `clamp_neg_i128` | `clamp_neg_i128` | modelled (dead code in Rust) |
| 551 | `saturating_abs_i128` | `saturating_abs_i128` | modelled |
| 564 | `neg_i128_to_u128` | `neg_i128_to_u128` | modelled |
| 578 | `u128_to_i128_clamped` | `u128_to_i128_clamped` | modelled |
| 592 | `struct TradeExecution` | `TradeExecution`, `.WF` | type |
| 604 | `trait MatchingEngine` | `MatchingEngine` (function type) | type |
| 621 | `MatchingEngine::execute_match` (declaration) | `MatchingEngine` | type |
| 633 | `struct NoOpMatcher` | `NoOpMatcher` | modelled |
| 636 | `NoOpMatcher::execute_match` | `NoOpMatcher` | modelled |
| 657 | `sanitize_params` | `sanitize_params` | modelled |
| 685 | `effective_max_funding_rate_bps_per_slot` | same | modelled |
| 693 | `validate_funding_rate` | same | modelled |
| 701 | `validate_exec_price_deviation` | same | modelled |
| 711 | `set_current_slot_monotonic` | same | modelled + proven |
| 720 | `warmup_cap_for` | same | modelled |
| 731 | (doc comment of `new`) | — | not an item |
| 735 | `RiskEngine::new` | `RiskEngine.new` | modelled + proven |
| 789 | `init_in_place` | `init_in_place` | modelled + proven |
| 836 | `is_used` | `is_used` | modelled + proven |
| 845 | `set_used` | `set_used` | modelled + proven |
| 851 | `clear_used` | `clear_used` | modelled + proven |
| 857 | `for_each_used_mut` | `for_each_used_mut`, `used_indices` | modelled + proven (visit order) |
| 872 | `for_each_used` | `for_each_used`, `used_indices` | modelled + proven |
| 894 | `set_pnl` | `set_pnl` | modelled + proven |
| 909 | `set_capital` | `set_capital` | modelled + proven |
| 920 | `recompute_aggregates` | `recompute_aggregates` | modelled + proven |
| 938 | `haircut_ratio` | `haircut_ratio` | modelled + proven |
| 959 | `signed_residual` | `signed_residual` | modelled |
| 971 | `effective_pos_pnl` | `effective_pos_pnl` | modelled + proven |
| 987 | `effective_equity` | `effective_equity` | modelled + proven |
| 1005 | `alloc_slot` | `alloc_slot` | modelled + proven |
| 1018 | `count_used` | `count_used` | modelled + proven |
| 1030 | `check_inflow` | `check_inflow` | modelled + proven |
| 1060 | `add_user` | `add_user` (via `add_account`) | modelled + proven |
| 1116 | `add_lp` | `add_lp` (via `add_account`) | modelled + proven |
| 1190 | `settle_maintenance_fee` | `settle_maintenance_fee`, `charge_maintenance_fee` | modelled + proven |
| 1257 | `settle_maintenance_fee_best_effort_for_crank` | same | modelled + proven |
| 1310 | `settle_warmup_to_capital_for_crank` | same | modelled + proven (conditional on callee) |
| 1319 | `pay_fee_debt_from_capital` | same | modelled + proven |
| 1340 | `touch_account_for_force_realize` | same | modelled + proven (conditional on callees) |
| 1355 | `avail_gross_of` | same | modelled |
| 1362 | `touch_account_for_liquidation` | same | modelled + proven (conditional on callees) |
| 1385 | `set_owner` | same | modelled + proven |
| 1407 | `set_reserved_pnl` | same | modelled + proven |
| 1426 | `deposit_fee_credits` | same | modelled + proven |
| 1455 | `add_fee_credits` | same | **test-only** (`cfg(any(test, feature="test", kani))`), modelled + proven |
| 1468 | `set_risk_reduction_threshold` | same | modelled + proven |
| 1474 | `risk_reduction_threshold` | same | modelled |
| 1489 | `close_account` | same | modelled + proven |
| 1546 | `free_slot` | same | modelled + proven |
| 1568 | `garbage_collect_dust` | `garbage_collect_dust`, `gc_scan`, `gc_visit`, `gc_snap_and_writeoff`, `swallowState` | modelled + proven |

The grep misses the `impl` blocks (`impl AccountKind`, `impl Account`, `impl MatchingEngine
for NoOpMatcher`, `impl RiskEngine`). Their items are listed above.

## Functions, specifications, theorems

`SlabInv M e` combines the following:

- `AggregatesExact`: `c_tot`, `pnl_pos_tot`, `total_open_interest`, `net_lp_pos` and
  `lp_sum_abs` equal the exact sums over the used slots; `lp_max_abs` bounds every LP
  position; `num_used_accounts` equals the number of used slots.
- `Conservation`: `c_tot + insurance ≤ vault`.
- `FreeListOK`: the free list is a finite, cycle-free walk over exactly the free slots.
- Array sizes: `accounts`, `used` and `next_free` have their Rust lengths.
- `vault ≤ u128::MAX`.

| Rust function (file:line) | Lean spec | Theorems | Status | Kani harness settled |
|---|---|---|---|---|
| `colada.rs:735` `new` | `RiskEngine.new` | `new_inv`, `empty_slab_inv`, `initial_chain` | proven | `proof_inv_holds_for_new_engine` (generalized to every `params` and every `M ≤ u16::MAX`) |
| `colada.rs:789` `init_in_place` | `init_in_place` | `init_in_place_inv` (hypotheses: zeroed memory, see Differences) | proven | `proof_init_in_place_satisfies_inv` (that harness calls `new`, see Differences) |
| `colada.rs:836–855` bitmap | `is_used`, `set_used`, `clear_used` | `is_used_iff`, `is_used_set_used`, `is_used_clear_used` | proven | — |
| `colada.rs:857`, `:872` walks | `for_each_used(_mut)`, `used_indices` | `used_indices_eq` (exactly the used slots, ascending, once each) | proven | — |
| `colada.rs:894` `set_pnl` | `set_pnl` | `set_pnl_aggregates`, `set_pnl_inv` (hypothesis `pnl_pos_tot + max(new,0) ≤ u128::MAX`) | proven | `proof_set_pnl_maintains_pnl_pos_tot`, `proof_set_pnl_preserves_conservation` |
| `colada.rs:909` `set_capital` | `set_capital` | `set_capital_aggregates`, `payout_capital_inv` | proven | `proof_set_capital_maintains_c_tot`, `proof_set_capital_decrease_preserves_conservation` |
| `colada.rs:920` `recompute_aggregates` | `recompute_aggregates` | `recompute_aggregates_sums`, `recompute_aggregates_noop` | proven | `proof_recompute_aggregates_correct` |
| `colada.rs:938` `haircut_ratio` | `haircut_ratio` | `haircut_ratio_le_one`, `haircut_num_le_residual` | proven | `proof_haircut_ratio_bounded`, `proof_haircut_ratio_formula_correctness` (bound part) |
| `colada.rs:971` `effective_pos_pnl` | same | `effective_pos_pnl_le` | proven | `proof_effective_pnl_bounded_by_actual` |
| `colada.rs:987` `effective_equity` | same | `effective_equity_le` (no hypothesis) | proven | `proof_effective_equity_with_haircut` (upper bound part) |
| `colada.rs:1005` `alloc_slot` | same | `alloc_slot_fresh` | proven | `proof_add_user_structural_integrity` (allocation part) |
| `colada.rs:1018` `count_used` | same | `count_used_eq` | proven | Kani `inv_structural` S1 |
| `colada.rs:1030` `check_inflow` | same | `check_inflow_ok` | proven | — |
| `colada.rs:1060` `add_user`, `:1116` `add_lp` | `add_account` | `add_account_conservation`, `add_account_inv` | proven | `proof_inv_preserved_by_add_user`, `proof_inv_preserved_by_add_lp`, `proof_add_user_structural_integrity` |
| `colada.rs:1190` `settle_maintenance_fee` | `settle_maintenance_fee`, `charge_maintenance_fee` | `charge_maintenance_fee_money`, `_conservation`, `_aggregates`, `_inv`, `settle_maintenance_fee_inv` | proven | `proof_settle_maintenance_deducts_correctly` (conservation part) |
| `colada.rs:1257` best-effort fee | same | `settle_maintenance_fee_best_effort_inv`, `settle_best_effort_frame` | proven | `proof_gap1_crank_with_fees_preserves_inv` (fee part) |
| `colada.rs:1310` warmup for crank | same | `settle_warmup_to_capital_for_crank_inv` (conditional) | proven | — |
| `colada.rs:1319` `pay_fee_debt_from_capital` | same | `pay_fee_debt_from_capital_inv` | proven | — |
| `colada.rs:1340` touch for force-realize | same | `touch_account_for_force_realize_inv` (conditional on callees) | proven | — |
| `colada.rs:1362` touch for liquidation | same | `touch_account_for_liquidation_inv` (conditional on callees) | proven | — |
| `colada.rs:1385` `set_owner` | same | `set_owner_inv` | proven | — |
| `colada.rs:1407` `set_reserved_pnl` | same | `set_reserved_pnl_inv` | proven | — |
| `colada.rs:1426` `deposit_fee_credits` | same | `deposit_fee_credits_inv` | proven | `proof_gap5_deposit_fee_credits_conservation` |
| `colada.rs:1455` `add_fee_credits` (test-only) | same | `add_fee_credits_inv` | proven | — |
| `colada.rs:1468` `set_risk_reduction_threshold` | same | `set_risk_reduction_threshold_inv` | proven | `proof_set_risk_reduction_threshold_updates` (invariant part only) |
| `colada.rs:1489` `close_account` | same | `close_account_spec`: the result keeps `SlabInv`; the payout equals the capital, which leaves both the vault and `c_tot`; insurance is unchanged; the slot is freed and empty | proven (conditional on `touch_account_full`) | `proof_close_account_preserves_inv`, `proof_close_account_structural_integrity` |
| `colada.rs:1546` `free_slot` | same | `free_slot_freelist`, `free_slot_inv`, `slotSum_free_slot` | proven | — |
| `colada.rs:1568` `garbage_collect_dust` | same | `gc_visit_spec`, `gc_scan_spec`, `free_fold_inv`, `garbage_collect_dust_inv` | proven | `proof_gc_dust_preserves_inv`, `proof_gc_dust_structural_integrity`, `fast_valid_preserved_by_garbage_collect_dust` |
| `colada.rs:657` `sanitize_params` | same | `sanitize_params_policy` (margin, fees, warmup ≥ 1, staleness < warmup, caps), `sanitize_params_WF` | proven | — |
| `colada.rs:693` `validate_funding_rate` | same | `validate_funding_rate_ok_iff` | proven | — |
| `colada.rs:701` `validate_exec_price_deviation` | same | `validate_exec_price_deviation_ok_iff` (prices `u64`) | proven | `proof_gap2_rejects_extreme_deviation_matcher` (one instance) |
| `colada.rs:720` `warmup_cap_for` | same | `warmup_cap_for_le` | proven | — |
| `colada.rs:959` `signed_residual` | same | `signed_residual_of_conservation` | proven | Kani `inv_accounting` |
| `colada.rs:1355` `avail_gross_of` | same | `avail_gross_of_le` | proven | — |
| `colada.rs:685` `effective_max_funding_rate_bps_per_slot`, `:1474` `risk_reduction_threshold` | same | (getters; used in the theorems above) | modelled | — |
| Kani `inv_structural` S1–S3 | — | `slab_inv_structural`, `garbage_collect_dust_cursor` (S4 for `gc_cursor`) | proven | `canonical_inv` structural part |

The Kani harnesses are concrete small states; each Lean theorem quantifies over every state
that satisfies its hypotheses.

### Width invariant (`RiskEngine.WF`)

`RiskEngine.WF M e`: every field fits its Rust type, and the arrays have their Rust lengths.
It is preserved by every operation in the range. Each theorem's hypotheses are the Rust
argument types: `now : u64`, `idx : u16`, `owner` and the matcher keys are `[u8; 32]`,
`reserved_pnl : u64`, `new_threshold : u128`, and `RiskParams` fields within their widths.

| Operation | Theorem |
|---|---|
| `new` | `new_WF` |
| `init_in_place` | `init_in_place_WF` |
| `sanitize_params` | `sanitize_params_WF` |
| `set_pnl` | `set_pnl_WF` |
| `set_capital` | `set_capital_WF` |
| `set_used` | `WF_set_used` |
| `clear_used` | `WF_clear_used` |
| `alloc_slot` | `alloc_slot_WF` |
| `add_user` | `add_user_WF` (via `add_account_WF`) |
| `add_lp` | `add_lp_WF` (via `add_account_WF`) |
| fee charge | `charge_maintenance_fee_WF` |
| `settle_maintenance_fee` | `settle_maintenance_fee_WF` |
| best-effort fee | `settle_best_effort_WF` |
| `pay_fee_debt_from_capital` | `pay_fee_debt_from_capital_WF` |
| touch for force-realize | `touch_account_for_force_realize_WF` (conditional) |
| touch for liquidation | `touch_account_for_liquidation_WF` (conditional) |
| `set_owner` | `set_owner_WF` |
| `set_reserved_pnl` | `set_reserved_pnl_WF` |
| `deposit_fee_credits` | `deposit_fee_credits_WF` |
| `add_fee_credits` | `add_fee_credits_WF` |
| `set_risk_reduction_threshold` | `set_risk_reduction_threshold_WF` |
| `set_current_slot_monotonic` | `set_current_slot_monotonic_WF` |
| `free_slot` | `free_slot_WF` |
| `close_account` | `close_account_WF` (conditional on `touch_account_full`) |
| `garbage_collect_dust` | `garbage_collect_dust_WF` (via `gc_visit_WF`, `gc_scan_WF`, `free_fold_WF`) |

### Per-account invariant (Kani `inv_per_account`)

`PerAccountInv M e` requires every used account to satisfy:

- PA1: `reserved_pnl ≤ max(pnl, 0)`.
- PA2: `pnl ≠ i128::MIN` and `position_size ≠ i128::MIN`.
- PA4: `warmup_slope_per_step ≠ u128::MAX`.

| Operation | Theorem | Hypotheses |
|---|---|---|
| `new` | `new_PAI` | — |
| `init_in_place` | `init_in_place_PAI` | — |
| fee charge | `charge_maintenance_fee_PAI` | — |
| `settle_maintenance_fee` | `settle_maintenance_fee_PAI` | — |
| best-effort fee | `settle_best_effort_PAI` | — |
| `pay_fee_debt_from_capital` | `pay_fee_debt_from_capital_PAI` | — |
| `set_owner` | `set_owner_PAI` | — |
| `set_reserved_pnl` | `set_reserved_pnl_PAI` | — (the Rust check enforces PA1) |
| `deposit_fee_credits` | `deposit_fee_credits_PAI` | — |
| `add_fee_credits` | `add_fee_credits_PAI` | — |
| `set_risk_reduction_threshold` | `set_risk_reduction_threshold_PAI` | — |
| `set_current_slot_monotonic` | `set_current_slot_monotonic_PAI` | — |
| `set_capital` | `set_capital_PAI` | — |
| `set_pnl` | `set_pnl_PAI` | the new PnL covers the reserve and is not `i128::MIN`: the caller's obligation, since `set_pnl` checks nothing |
| `free_slot` | `free_slot_PAI` | — |
| `add_user` / `add_lp` | `add_account_PAI` | `SlabInv` |
| `garbage_collect_dust` | `garbage_collect_dust_PAI` | as for `garbage_collect_dust_inv` |
| `close_account` | `close_account_PAI` | the touch keeps both invariants |
| touch wrappers | `touch_account_for_force_realize_PAI`, `touch_account_for_liquidation_PAI` | the callees keep the invariant |

PA3 ("an LP has a non-zero owner") is skipped by Kani itself, and it does not hold: `add_lp`
writes a zero owner (`colada.rs:1163`).

`garbage_collect_dust_cursor` proves that after a dust collection the GC cursor indexes a slot
(Kani `inv_structural` S4).

The generated field lemmas `WF_set_<field>`, `Account.WF_set_<field>` and
`RiskParams.WF_set_<field>` are helpers: each says that writing one in-width field keeps the
record in width.

### Functions that mutate state before a later check can fail

- `add_user` / `add_lp` credit the vault and insurance (`colada.rs:1079–1081`,
  `:1140–1142`) before `alloc_slot()?`. `alloc_slot` fails only when the free list is empty
  while `num_used_accounts < max_accounts`. `add_account_inv` shows this cannot happen under
  `SlabInv`.
- `settle_maintenance_fee` charges the fee (`:1205–1240`) before the `Undercollateralized`
  margin check (`:1243–1248`). Every caller propagates with `?`.
- `close_account` runs `touch_account_full` (`:1499`) and forgives fee debt before the
  position, PnL and vault checks.
- `touch_account_for_force_realize` and `touch_account_for_liquidation` (`:1340`, `:1362`):
  each step uses `?`, but the crank calls them with `.is_ok()` / `let _ =`, so the steps done
  before an error persist. They are modelled with `StResult`.
- `deposit_fee_credits` checks everything before mutating (no partial state).

### Swallowed errors

- `settle_warmup_to_capital_for_crank`: `let _ = self.settle_warmup_to_capital(idx)`
  (`:1312`).
- `garbage_collect_dust`: `let _ = self.settle_maintenance_fee_best_effort_for_crank(...)`
  (`:1598`), modelled by `swallowState`.
- `touch_account_for_force_realize` / `_for_liquidation`: the `let _ = …?` on the fee step
  discards only the `Ok` amount; the error still propagates.

## Open

- **Kani `inv_accounting` (`signed_residual` solvent) implies `Conservation`.**
  - Statement tried: `(signed_residual e.vault e.c_tot e.insurance_fund.balance).1 = true → Conservation e`.
  - It does not hold when `c_tot + insurance > u128::MAX` (the obligations sum saturates), so
    it is not committed. The converse, `signed_residual_of_conservation`, is proven.
- **`set_pnl` without the no-overflow hypothesis.**
  - Statement tried: `AggregatesExact M e → is_used M e idx → AggregatesExact M (set_pnl e idx new)`.
  - It does not hold in general, so it is not committed. The committed theorem carries the
    hypothesis `pnl_pos_tot + max(new, 0) ≤ u128::MAX`.
- **`fee_credits` never increases on a maintenance-fee charge** (generalization of
  `proof_fee_credits_never_inflate_from_settle`).
  - Statement tried: `(acct (charge_maintenance_fee e idx now dt).1 idx).fee_credits ≤ (acct e idx).fee_credits`.
  - It does not hold for every fee and `dt` (the `as i128` cast at `:1220`), so it is not
    committed.
- **Exact payout when profit is fully backed.**
  - Statement tried: `(haircut_ratio e).1 = (haircut_ratio e).2 → 0 < pnl → effective_pos_pnl e pnl = pnl.toNat`.
  - It does not hold when `pnl · h_num > u128::MAX` (the product saturates, `colada.rs:982`), so it
    is not committed. The upper bounds `effective_pos_pnl_le` and `effective_equity_le` are
    proven.
- **Callees outside this range** (`touch_account`, `settle_mark_to_oracle`,
  `update_warmup_slope`, `settle_warmup_to_capital`, `touch_account_full`). The theorems about
  their callers assume these preserve `SlabInv`; that assumption is for the scopes that own
  them.

## Axioms

`#print axioms` was run on all 291 theorems of `Proofs/Accounts.lean` and `Bitmap.lean`
(about 60 of them are generated field-update helpers):

- 75 depend on no axiom.
- 52 depend on `[propext]`.
- 80 depend on `[propext, Quot.sound]`.
- 84 depend on `[propext, Classical.choice, Quot.sound]`.

No `sorryAx` and no project axiom.

## Differences between the Rust and the earlier draft or the Kani statements

- `proof_init_in_place_satisfies_inv` never calls `init_in_place`: it builds the engine with
  `new()`. In Lean, `init_in_place_inv` needs `net_lp_pos = 0` and `lp_sum_abs = 0` as
  hypotheses: they are part of the documented zeroed-memory prerequisite (`:784`), not of the
  guard (`:789–809`).
- Kani `inv_structural` S0 requires `params.max_accounts == MAX_ACCOUNTS`. `sanitize_params`
  (`:679`) accepts any smaller value. `SlabInv` has no such restriction.
- Kani `inv_accounting` (A1) is the `signed_residual` test, whose obligations sum
  `c_tot + insurance` saturates at `u128::MAX`. Lean `Conservation` uses the exact sum.
  `signed_residual_of_conservation` gives one direction. The other direction fails for
  `vault = c_tot = u128::MAX`, `insurance = 1`.
- Kani `inv_aggregates` compares the aggregates with saturating sums. `AggregatesExact` uses
  exact sums, and `recompute_aggregates_sums` states when the two agree (both totals
  `≤ u128::MAX`).
- `garbage_collect_dust` relies on `MAX_ACCOUNTS` being a power of two (`:41`): with any other
  mask a scan window could visit a slot twice and free it twice. This assertion is the
  `hpow` hypothesis of `garbage_collect_dust_inv`.
- The Kani PA3 comment says the owner is "set during add_lp"; `add_lp` writes `[0; 32]`
  (`colada.rs:1163`).
- Rust `add_user` and `add_lp` are the same function except for the kind byte and the matcher
  keys. Lean models both through the shared body `add_account`.
- The Kani harnesses fix concrete states (fee 1 per slot, one dust account, …). The Lean
  theorems hold for every state satisfying `SlabInv` and the stated hypotheses.
