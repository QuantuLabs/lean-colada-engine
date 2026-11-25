# Scope FB: `percolator/tests/kani.rs` harnesses 55, 56, 58, 59, 60, 61, 62 (liquidation and crank deltas)

Rust: `colada-engine/percolator` at commit 5a45cbd. Lean, namespace `ColadaEngine.Percolator.KaniFB`:

- `ColadaEngine/Percolator/Kani/FinalFB.lean` (imports `Kani/Part2Q5`, hence `Proofs/Keeper.lean`):
  open interest through `liquidate_at_oracle`, harness 58.
- `ColadaEngine/Percolator/Kani/FinalFBb.lean` (imports `FinalFB`, `Kani/Part2Q4`): harness 60.
- `ColadaEngine/Percolator/Kani/FinalFBc.lean` (imports `Kani/Part3R5`): frames of `execute_trade`
  on non-negative credit balances (wt/i's model, `Percolator/Trading.lean`).
- `ColadaEngine/Percolator/Kani/FinalFBd.lean` (imports `FinalFBc`, `Kani/Part2Q2`): harness 55 end to end.

Every theorem is about the executable model the trace replay runs, for every engine state, every
`MAX_ACCOUNTS`, every slot and every oracle price. Existing lemmas are reused, not restated:
`liquidate_at_oracle_no_dust`, `liquidate_at_oracle_partial_above_mm`, `liquidate_at_oracle_n1`
(Part2Q5), `kani59_liquidation_conservation` (Part2Q4), `tradeCommit_fee` (Part2Q2), the `Trip`
calculus (Part2Q5), the `AllPost` calculus and the split forms `close_core_split`,
`slice_core_split`, `closeRest`, `sliceRest`, `closeTail` (Proofs/Keeper.lean), the `Up` frames and
`InR`, `satI_inR`, `satI_self` (Part3R5), `tradeSettle_samePos` (Proofs/Trading.lean),
`tradeFee_lt` (Part3R3b).

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `liquidate_at_oracle` (colada.rs:2242) | `liquidate_at_oracle` (Liquidation.lean) | `liquidate_at_oracle_oi_decreases` (FinalFB) | proven | 58, 60 (open-interest assertion) |
| `oracle_close_position_core` (colada.rs:2162) | `oracle_close_position_core` (Liquidation.lean) | `close_core_OI` (never raises open interest, every outcome), `core_CloseOI` (strictly lowers it when it reports a close) | proven | 58, 60 |
| `oracle_close_position_slice_core` (colada.rs:2056) | `oracle_close_position_slice_core` (Liquidation.lean) | `slice_core_OI`, `slice_CloseOI`, `slice_TRO` (the `tryR`-caught form, `Overflow` fallback included) | proven | 58, 60 |
| `charge_liquidation_fee_delta` (colada.rs:2011) | idem | `charge_fee_OI` | proven | 58, 60 |
| `touch_account_for_liquidation` (colada.rs:1362) | `KeeperLocal.touch_account_for_liquidation` (Liquidation.lean) | `touch_liq_OI`, `fee_OI`, step frames `oi_set_slot`, `oi_touch`, `oi_mark_be`, `oi_slope`, `oi_warmup`, `oi_best_effort`, `oi_charge_maint`, `oi_pay_fee`, `oi_warmLoss` | proven | 58, 60 |
| `execute_trade` (colada.rs:2978) | `execute_trade` (Trading.lean) | `execute_trade_fee_credits_exact` (FinalFBd) | proven | 55 (end to end) |
| `execute_trade` fill (colada.rs:3076–3449) | `tradeFill` (Trading.lean) | `tradeFill_fee_credits_exact` (FinalFBd); frames `tradeSettle_keep`, `tradeAfter_keep` and their step lemmas (FinalFBc) | proven | 55 |

## Harnesses

| # | Harness | Rust line | Lean theorem | Status | Assumptions dropped | Assumptions kept |
|---|---|---|---|---|---|---|
| 55 | `proof_trading_credits_fee_to_user` | kani.rs:2650 | `execute_trade_fee_credits_exact` (FinalFBd); the harness's 1 000 is `tradeFee 10 10^6 10^6` (Part2Q2 `example`) | proven for every value (harness setting kept, below) | capital 10^6 each, vault 2·10^6, insurance 10^5, slot 100, price 10^6, size 10^6, fee bps 10, `MAX_ACCOUNTS = 4` | the harness's own setting: no maintenance fee (`test_params`, kani.rs:46: `maintenance_fee_per_slot = 0`) and a fresh user (credits 0; the theorem takes any non-negative `i128` balance); the matcher fills a non-zero size (`NoOpMatcher` fills the requested 10^6; a zero fill returns `Ok` without trading, colada.rs:3054); LP slot ≠ user slot and the user slot is in the slab (`tradeChecks`) |
| 56 | `proof_keeper_crank_charges_elapsed_slots_without_forgiveness` | kani.rs:2699 | unchanged: `kani56_crank_no_forgiveness`, `kani56_charge_exact` (Part2Q4) | partly proven (no change) | — | — |
| 58 | `proof_lq1_liquidation_reduces_oi_and_enforces_safety` | kani.rs:2843 | `kani58_liquidation_safety` (FinalFB): open interest strictly decreases (`liquidate_at_oracle_oi_decreases`), dust rule, above maintenance margin when a position remains, PnL ≥ 0 (stronger than N1) | proven for every value | the single-account engine, deposit 500, position 10^7 at entry 10^6, oracle 10^6, slot 0 | the maintenance rate is a `u64` (field type), margin clause only; the theorem is about every `Ok(true)` (the harness's `is_ok() && unwrap()` is the non-vacuity of its fixture) |
| 59 | `proof_lq2_liquidation_preserves_conservation` | kani.rs:2912 | unchanged: `kani59_liquidation_conservation` (Part2Q4) | partly proven (no change) | — | — |
| 60 | `proof_lq3a_profit_routes_through_adl` | kani.rs:2967 | `kani60_liquidation_oi_dust_conservation` (FinalFBb): open interest strictly decreases, dust rule, `c_tot + insurance ≤ vault`, vault unchanged | partly proven: open interest, dust and the primary conservation invariant; the extended `check_conservation` clause open (as 59) | two users, capitals 100 / 100 000, insurance 10 000, positions ±10^7 at entry = oracle 10^6, slot 100 | as 59: `RiskEngine.WF`, `idx < MAX_ACCOUNTS`, `c_tot + insurance ≤ vault`, the account's capital ⊆ `c_tot`, positive PnL ⊆ `pnl_pos_tot` (implied by the `check_conservation` the harness asserts before) |
| 61 | `proof_lq4_liquidation_fee_paid_to_insurance` | kani.rs:3040 | unchanged: `kani61_fee_to_insurance` (Part2Q4) | partly proven (no change) | — | — |
| 62 | `proof_keeper_crank_best_effort_liquidation` | kani.rs:3096 | unchanged: `keeper_crank_best_effort` (Part2Q2b) | partly proven (no change) | — | — |

## Open

- **59 / 60, extended `check_conservation`** (`Utilities.lean`, colada.rs:3601). Statement tried:
  `check_conservation M e o = true → (liquidate_at_oracle M idx now o).exec e = (.ok true, e') →
  check_conservation M e' o = true`. Not proven for every state: the check compares the vault with
  capital + insurance + every account's settled PnL + mark at face value, and a close that writes
  off an uncovered loss (colada.rs:2223, `set_pnl(idx, 0)`) raises that sum while the vault stays
  put. The clause therefore needs a hypothesis of the form "the liquidation writes off nothing"
  (the account's realized loss is covered by its capital), as in the harness (oracle = entry, mark
  0). Not attempted under that hypothesis in the time box: it needs a fold lemma for
  `usedIndices`/`conservationStep` under a one-slot change, which does not exist yet.
- **61, whole operation.** `Δinsurance = maintenance paid in touch_account_for_liquidation + every
  liquidation fee charged`. The open-interest walk of `FinalFB.lean` (`Trip` over
  `liquidate_at_oracle` with a close-outcome postcondition) is the template; the missing piece is a
  ledger postcondition per step (`insurance + capital_idx` constant through the fee steps, moved by
  the warmup loss/profit halves only), not written.
- **56, whole crank.** As q4.md: needs a frame "a crank visit of a flat, already-charged account
  moves no insurance" through `crank_visit` and the loop invariant "only the caller's slot is used"
  through `crank_loop`; not started.
- **62, no panic.** As q2.md: `usedWord`/`accountAt` bounds under `RiskEngine.WF`, the `strict`
  counters of `crank_visit` (`chkU 32`/`chkU 16` on loop-bounded counts) and the liquidation-fee
  formula (`strict` in `charge_liquidation_fee_delta`, which needs `liquidation_fee_bps` bounded);
  not started.

## Axioms (`#print axioms`)

| Theorem | Axioms |
|---|---|
| `liquidate_at_oracle_oi_decreases` | propext, Quot.sound |
| `kani58_liquidation_safety` | propext, Classical.choice, Quot.sound |
| `kani60_liquidation_oi_dust_conservation` | propext, Classical.choice, Quot.sound |
| `tradeFill_fee_credits_exact` | propext, Classical.choice, Quot.sound |
| `execute_trade_fee_credits_exact` | propext, Classical.choice, Quot.sound |

No `sorry`, `native_decide`, `bv_decide` or added axiom.

## Differences found between the Rust and the earlier draft or the Kani statements

- **55**: the commit-stage statement (lane Q2) is now end to end. The end-to-end "credits rise by
  exactly the fee" depends on two settings the harness fixes: no maintenance fee (else the fill
  first charges it, colada.rs:3125) and a non-negative prior balance (else the fill's warmup
  settlement may repay fee debt from capital). Both are named preconditions.
- **58 / 60**: the open-interest assertion holds on every path that returns `Ok(true)`, including
  the partial close failing with `Overflow` and retried as a full close from the partly written
  state, and the post-fee follow-up close; open interest never rises on any `Ok` path.
- **60**: the harness's name ("profit routes through ADL") does not match its assertions, which are
  open interest, conservation and dust; the Lean statement follows the assertions.
