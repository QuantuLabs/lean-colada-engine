# Scope C: funding and the secure reference price

Rust: `colada-engine` at 5a45cbd. Specs: `ColadaEngine/Spec/Funding.lean`, `ColadaEngine/Spec/Secure.lean`.
Every spec was run (`#eval`) against every vector of the Rust unit tests (`tests/funding.rs`, math.rs secure tests, including the 1388-atom round trip) and matches.

| Rust function | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| funding.rs:26 `clamp_funding_premium_q32` | `clampPremium` | via `fundingRate_closed` | proven | (part of) `funding_rate_deadband_and_cap` |
| funding.rs:39 `div_i128_trunc_toward_zero` | `divTrunc` | used in `indexStep_closed` | proven | — |
| funding.rs:49 `funding_rate_q64_64_from_premium_q32` | `fundingRate` | `fundingRate_closed`, `fundingRate_props`, `fundingRate_mono`, `rateClosed_*` | proven | `funding_rate_deadband_and_cap` (every i64, was i32 + 2 extremes) |
| funding.rs:59 `funding_index_step_q64_64` | `indexStep` | `indexStep_closed`, `indexStep_zero`, `indexStep_invariant`, `indexStep_split`, `indexChain_eq_single`, `capped_product_fits`, `indexStep_capped` | proven | `kani1_funding_index_step_preserves_invariant`, `..._invariant_any_numerator`, `..._invariant_i32_r32_k16`, `kani1_funding_index_representation_unique(_i32)` (`tdiv9000_unique`), `kani1_funding_index_two_chunks_equal_one_full`/`_r32_k16`, `funding_index_partitioned_accrual_*`, `funding_index_carry_reconstructs_numerator_*`, `funding_index_zero_elapsed_identity`, `funding_slot_advancement` |
| funding.rs:105 `funding_pnl_for_signed_size_values` | `fundingPnl` | `fundingPnl_closed`, `fundingPnl_exact`, `settleChain_exact`, `settleChain_eq_single`, `fundingPnl_long_short`, `fundingPnl_long_short_zero_carry` | proven | `kani1_funding_pnl_settlement_invariant_all`, `..._any_numerator`, `kani1_funding_pnl_split_equals_single_full`, `kani1_funding_pnl_long_short_zero_sum_all`/`_s16_d64`, `funding_pnl_floor_remainder_canonical` |
| funding.rs:141 `div_i128_floor` | `divFloor` | `divFloor_pos`, `divFloor_q64`, `divFloor_pos_eq` | proven (positive divisors, the only ones used) | — |
| funding.rs:156 `price_pnl_for_quote_notional` (saturates on both sides, see `pnl.md`) | `pricePnl` | `pricePnl_closed`, `pricePnl_ok`, `pricePnl_ok_of_close_le`, `pricePnl_clamp`, `pricePnl_loss_saturates`, `pricePnl_gain_saturates`, `pricePnl_floor` | proven | `price_pnl_one_directional_rounding`, `kani1_wide_price_pnl_rounding_entry100` |
| math.rs:482 `funded_signed_floor` | `fundedSignedFloor` | `signedFloor_eq` | proven | — |
| math.rs:490 `funded_net_and_capped` | `fundedNet` | `fundedNet_closed`, `fundedNet_caps`, `fundedPriceLeg_floor`, `fundedFundingLeg_floor`, `fundedFundingLeg_payer_receiver` | proven | `kani1_funded_funding_floor_all_values`/`_s8`, `kani1_funded_price_floor_entry_u16`, `kani1_funded_funding_payer_receiver_zero_sum`, `kani1_wide_debit_only_funding_against_payer`, `kani1_wide_funded_net_respects_caps`, `funded_net_respects_caps`, `funded_mixed_price_and_half_index_signed_floor`, `debit_only_fractional_funding_rounds_against_payer` |
| math.rs:545/554 `secure_reference_step(_at)` | `referenceStep`, `referenceStepAt` | `referenceStepAt_frozen`, `delta_cap`, `stepOk_cases`, `referenceStepAt_props` | proven | `secure_reference_frozen_and_zero_elapsed` (frozen half), `secure_reference_nonzero_elapsed_rate_and_step_cap_*` (step cap and direction; not the exact per-rate amount) |
| math.rs:589 `secure_fill` / :613 `checked_secure_fill` | `fill`, `checkedFill` | `fill_eq_checked` | equality proven; direction OPEN | `secure_fill_checked_directional_rounding_bounds_*` (equality half only) |
| math.rs:625/629 `secure_breaker_allows_open(_sides)` | `breakerAllowsOpen`, `breakerAllowsOpenSides` | none | spec only | — |

## Open
- `checkedFill_buy`: `0 < p → checkedFill x p ref true = ok v → p ≤ v ∧ ref ≤ v * 2^32 ∧ x ≤ v` (a buy never fills better than the oracle, the reference or the quote). Stuck on peeling the last narrowing `if` of the `Except` result (`cases` on the residual `ite` fails with dependent elimination); the arithmetic part (`x * 2^32 ≤ s * x / p` from `s ≥ p * 2^32`) was proven inside the attempt.
- `checkedFill_sell`: `0 < p → checkedFill x p ref false = ok v → v = 1 ∨ (v ≤ p ∧ v * 2^32 ≤ ref ∧ v ≤ x)`. Same blocker.
- No theorem for the breaker (the property is its definition).
- Secure spec models the U256 helpers by their exact `Nat` meaning; tying them to the limb code is the U256 scope.
- `indexStep_split` is one-directional: a split can succeed where the single step fails (rate 2^126, gaps 1 + 1: the single product overflows). With a rate from `fundingRate` this cannot happen (`capped_product_fits`).

## Axioms
`#print axioms` for every theorem (raw output in the lane folder, `axioms-funding.txt`, `axioms-secure.txt`): only Lean's standard `propext`, `Classical.choice`, `Quot.sound` (several use fewer; `rate_consts` uses none). No `bv_decide`, no `native_decide`, no `sorry`.

## Differences found between the Rust and the earlier draft or the Kani statements
1. Draft L6 and Kani `kani1_funding_index_two_chunks_equal_one_*` assume the carry has the rate's sign. Not needed: chunk invariance holds for any carry with `|carry| < 9000` (proven, `indexStep_split`). The draft's "may be refuted for mixed-sign carry" is false. The `|carry| < 9000` bound is needed: carry 20000, rate -5000, gaps 1 and 2 give index 1 vs 0.
2. Draft L5-L7 ignore overflow; the Lean statements carry the Rust errors, and prove a single successful accrual implies the split one succeeds (`indexStep_split`), and that a capped rate never overflows the product (`capped_product_fits`).
3. The 3 % premium clamp (`MAX_FUNDING_PREMIUM_Q32`) never changes the rate: the 0.1 % rate cap already binds from a premium of 34,359,739 / 2^32 (about 0.8 %) (`fundingRate_closed`). Not a bug, dead logic.
4. `price_pnl_for_quote_notional` is asymmetric: a profit above `i64::MAX` saturates, a loss below `i64::MIN` errors (`pricePnl_closed`).
5. Draft L8 (secure fill) matches the Rust exact path; the Rust also saturates (buy to `u64::MAX`, sell to 1) and the checked version errors with `InvalidNarrowing` above `u64::MAX` on buys only (sells can never exceed `p`).
