# Scope FL: `percolator/tests/kani.rs` harnesses 29, 30, 59, 60, 61, 66, 67

Rust: `colada-engine/percolator` at commit 5a45cbd. Lean, namespace
`ColadaEngine.Percolator.KaniFL`:

- `ColadaEngine/Percolator/Kani/FinalFL.lean` (imports `Kani/FinalFF`, `Kani/Part2Q4`,
  `Percolator/Utilities`): harnesses 59, 60, 61, 66, 67 on their own fixtures, every assertion.
- `ColadaEngine/Percolator/Kani/FinalFLb.lean` (imports `FinalFL`, `Kani/FinalFCGc2`): harness 30
  for every trade size it admits.
- `ColadaEngine/Percolator/Kani/FinalFLc.lean` (imports `Kani/FinalFB`): the insurance balance
  through `liquidate_at_oracle`, every state, every outcome (harness 61, whole operation).
- `ColadaEngine/Percolator/Kani/FinalFLd.lean` (imports `FinalFL`): harness 29, `is_ok()` half,
  for every deposit and withdrawal it admits.
- `ColadaEngine/Percolator/Kani/FinalFLe.lean` (imports `FinalFLc`): one-slot frames (`FrP`: no
  other account, the bitmap and the funding index unchanged) of the liquidation's steps, for
  the general-state conservation fold.

The harness fixtures are rebuilt step by step from the harness source (`RiskEngine::new` with
`test_params` = `kaniTestParams` of FinalFF, `add_user`/`add_lp`, `deposit`, the direct field
writes, `sync_engine_aggregates` = `syncAggregates`: `recompute_aggregates` then the saturating
sum of `|position|` over used slots, `kani.rs:453`) and run by the kernel (`decide +kernel`) on the
executable model the trace replay runs, at `MAX_ACCOUNTS = 4` (`kani.rs` is compiled with it,
`colada.rs:28`, and `test_params.max_accounts = 4`, `kani.rs:43`). Where the harness has a
symbolic input (29: deposit and withdrawal; 30: trade size), every admissible value is covered:
by enumeration in the kernel for the part that is finite and small, by a proof for every value
for the rest. Existing lemmas are reused: `kaniTestParams` (FinalFF), `KaniValid` (FinalFCGc2),
the `AllPost` calculus, `close_core_split`, `slice_core_split`, `closeRest`, `sliceRest`,
`closeTail`, `settle_warmup_split`, `warmLoss`, `warmProfit`, `vpure` (Proofs/Keeper.lean),
`withdraw_keeps_valid_flat` (FinalFA7), `kani61_fee_to_insurance_sanitized` (FinalFBb).

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `liquidate_at_oracle` (colada.rs:2242) | `liquidate_at_oracle` (Liquidation.lean) | `kani59_harness`, `kani60_harness`, `kani61_harness`, `kani66_harness`, `kani67_harness` (FinalFL) | proven on the harness fixtures | 59, 60, 61, 66, 67 |
| `check_conservation` (colada.rs:3601) | `check_conservation` (Utilities.lean) | idem (before and after the liquidation) | proven on the harness fixtures | 59, 60, 66, 67 |
| `liquidate_at_oracle` (colada.rs:2242) | idem | `liquidate_Ins`, `kani61_insurance_never_decreases` (FinalFLc) | proven, every state, every outcome | 61 (whole operation: insurance never decreases) |
| `touch_account_for_liquidation` (colada.rs:1362) | `KeeperLocal.touch_account_for_liquidation` | `touch_liq_Ins`, `fee_Ins`; step frames `ins_set_slot`, `ins_touch`, `ins_slope`, `ins_mark_be`, `insI_best_effort`, `insI_charge_maint` | proven | 61 |
| `settle_warmup_to_capital` (colada.rs:3490), `pay_fee_debt_from_capital` (colada.rs:1319) | `KeeperLocal.settle_warmup_to_capital`, `pay_fee_debt_from_capital` (Warmup.lean) | `insI_warmup`, `ins_warmLoss`, `insI_pay_fee` | proven | 61 |
| `oracle_close_position_core` (colada.rs:2162), `oracle_close_position_slice_core` (colada.rs:2056) | idem (Liquidation.lean) | `close_core_Ins`, `slice_core_Ins`, `closeRest_Ins`, `sliceRest_Ins`, `closeTail_Ins` | proven | 61 |
| `charge_liquidation_fee_delta` (colada.rs:2011) | idem | `charge_fee_Ins` | proven | 61 |
| `touch_account_for_liquidation` (colada.rs:1362), close tail, `charge_liquidation_fee_delta` (colada.rs:2011) | idem | `touch_liq_Fr`, `fee_Fr`, `closeTail_Fr`, `charge_fee_Fr`; step frames `frP_set_slot`, `frP_touch`, `frP_slope`, `frP_mark_be`, `frP_warmup`, `frP_warmLoss`, `frP_pay_fee`, `frP_charge_maint`, `frP_best_effort` (FinalFLe) | proven, every state, every outcome | 59, 60, 66, 67 (piece of the every-state fold; see Open) |
| `execute_trade` (colada.rs:2978) | `execute_trade` (Trading.lean) | `kani30_harness`, `h30All_true`, `validB_sound` (FinalFLb) | proven for every admissible size | 30 |
| `withdraw` (colada.rs:2747) | `withdraw` (Vault.lean) | `withdraw_eq_pre` (= settlement prefix `withdrawPre` then `withdrawCommit`), `withdrawCommit_ok_flat`, `kani29_withdraw_ok` (FinalFLd) | proven for every admissible value | 29 (`is_ok()` half) |

## Harnesses

| # | Harness | Rust line | Lean theorem | Status | Assumptions dropped | Assumptions kept |
|---|---|---|---|---|---|---|
| 29 | `fast_valid_preserved_by_withdraw` | kani.rs:1684 | `kani29_withdraw_ok` (FinalFLd) + `withdraw_keeps_valid_flat` (FinalFA7) | proven for every value the harness admits | — | the harness's own ranges: `0 < deposit < 10 000`, `0 < withdraw ≤ deposit`, fresh engine, slot 0, oracle 10^6 |
| 30 | `fast_valid_preserved_by_execute_trade` | kani.rs:1709 | `kani30_harness` (FinalFLb) | proven for every value the harness admits (all 198 sizes) | — | the harness's fixture (user and LP with capital 100 000 each, vault 200 000), `delta ≠ 0`, `|delta| < 100` |
| 59 | `proof_lq2_liquidation_preserves_conservation` | kani.rs:2912 | `kani59_harness` (FinalFL); every state: `kani59_liquidation_conservation` (Part2Q4) | proven (the harness as written); the extended clause for every state stays open (below) | — | the harness fixture |
| 60 | `proof_lq3a_profit_routes_through_adl` | kani.rs:2967 | `kani60_harness` (FinalFL); every state: `kani60_liquidation_oi_dust_conservation` (FinalFBb) | proven (the harness as written: OI decrease, conservation, dust); extended clause for every state open | — | the harness fixture |
| 61 | `proof_lq4_liquidation_fee_paid_to_insurance` | kani.rs:3040 | `kani61_harness` (FinalFL: Δinsurance = 10 000, position closed); every state: `kani61_insurance_never_decreases` (FinalFLc), `kani61_fee_to_insurance_sanitized` (FinalFBb) | proven (the harness as written); every state: insurance never decreases in any outcome, first fee step exact | — | every-state theorem: the insurance balance is a `u128` (field type) |
| 66 | `proof_liq_partial_3_routing_is_complete_via_conservation_and_n1` | kani.rs:3273 | `kani66_harness` (FinalFL: every assertion incl. `check_conservation` before/after, partial fill, N1, dust, above maintenance) | proven (the harness as written) | — | the harness fixture (`liquidation_fee_bps = 0`) |
| 67 | `proof_liq_partial_4_conservation_preservation` | kani.rs:3355 | `kani67_harness` (FinalFL) | proven (the harness as written) | — | the harness fixture |

The fixture theorems state the harness's own `assert!`s literally (`Ok(true)` included), so a
model change that broke one of them breaks the build. The harness's `check_conservation` calls
use `DEFAULT_ORACLE = 1_000_000` (`kani.rs:29`), equal to the liquidation price in 59, 66, 67;
60 passes the same value.

## Open

- **59 / 60 / 66 / 67, extended `check_conservation` for every state.** Statement tried (as in
  scope FB): `check_conservation M e o = true → (liquidate_at_oracle M idx now o).exec e =
  (.ok true, e') → check_conservation M e' o = true`. False in general (scope FB: a close that
  writes off an uncovered loss raises the expected sum while the vault stays put). The
  hypotheses it needs, read off the model step by step, are: (i) no write-off — after the warmup
  settlement of each close the account's PnL is ≥ 0 (`Liquidation.lean` `oracle_close_position_core`,
  last `set_pnl _ _ 0`); (ii) no haircut loss — the profit half of the warmup settlement converts
  at a full haircut ratio or converts nothing (`warmProfit`: `y = x · h_num / h_den`, the
  difference `x − y` leaves the expected sum); (iii) the reserved PnL of the account stays ≤ its
  positive PnL after the mark (`conservationStep` `per_account_ok`; a mark loss in
  `settle_mark_to_oracle_best_effort` can lower PnL below the reservation); (iv) no `i128`/`u128`
  saturation in the fold sums. Under (i)–(iv) the proof needs a fold lemma for
  `Local.usedIndices`/`conservationStep` under a change confined to one slot (the liquidation
  writes only slot `idx` and globals) plus a per-step ledger `capital + settled PnL + mark +
  insurance` through the `AllPost` walk of `liquidate_Ins`; not written in the time box.
  Done towards it: the one-slot frames of FinalFLe (touch, fee, close tail, liquidation fee).
  Missing: the same frame through `closeRest`/`sliceRest` (the writes of a close after the mark)
  and the whole `liquidate_at_oracle`. Tried: the `kfr_step` walk of FinalFLe (the `kins_step`
  walk of FinalFLc with `FrP idx E0` as postcondition); on `closeRest`/`sliceRest` it exceeds
  1 600 000 heartbeats in `whnf` (the alternatives of the step macro try to unify the
  full-record write `{ e with total_open_interest := oi }` against `pure`/`setAcct`), so these
  two need a hand-written walk with explicit frame terms.
- **61, exact whole-operation delta for every state.** Proven: insurance never decreases
  (`kani61_insurance_never_decreases`) and the first fee charge is exact (FinalFBb). Not proven:
  `Δbalance = Δfee_revenue` or `Δinsurance = maintenance paid + liquidation fees paid`. The walk
  needs the conservation side conditions (`Side`, Proofs/Keeper.lean) inside each credit step to
  rule out saturation of `balance + pay`, i.e. a combined `Side ∧ ledger` invariant re-walked
  through every step (the existing `liquidate_side` gives `Side` only at step boundaries).

## Axioms (`#print axioms`)

| Theorem | Axioms |
|---|---|
| `kani59_harness`, `kani60_harness`, `kani61_harness`, `kani66_harness`, `kani67_harness` | propext, Quot.sound |
| `kani30_harness` | propext, Quot.sound |
| `kani29_withdraw_ok`, `withdraw_eq_pre`, `withdrawCommit_ok_flat` | propext, Quot.sound |
| `kani61_insurance_never_decreases`, `liquidate_Ins` | propext, Classical.choice, Quot.sound |
| `touch_liq_Fr`, `charge_fee_Fr` | propext, Quot.sound |
| `closeTail_Fr`, `fee_Fr` | propext |

No `bv_decide`, no `native_decide`: the fixtures are evaluated by the kernel (`decide +kernel`).
Build cost: FinalFLd's 20 kernel chunks of 500 deposits take ~43 s and peak at ~1.1 GB (one chunk
of 9 999 peaks above 2 GB).

## Differences found between the Rust and the earlier draft or the Kani statements

- Harnesses 59, 60, 66, 67 assert `check_conservation` after the liquidation; the property
  holds on their fixtures (oracle = entry, every loss covered by capital) but not for every
  state; see Open for the exact conditions.
- Harness 61's whole-operation statement in the table of scope FB ("Δinsurance = maintenance
  paid + every liquidation fee charged") holds on the fixture; for every state only the
  monotone half is proven here.
