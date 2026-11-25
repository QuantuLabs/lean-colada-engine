# Scope D: differential vectors (Rust side)

Lane D writes no Lean. It produces, for every public function of `math.rs`, `funding.rs`,
`margin.rs`, `solvency.rs` and `discovery.rs`, a file of inputs and exact Rust outputs that the
Lean specifications must reproduce (`diff/`, format in `docs/VECTORS.md`). A vector is evidence,
not a proof: the column "Kani harness" names the harnesses whose property the vectors exercise,
none is settled by them. 54 public functions, 54 covered, 20,000 vectors each by default;
56 of 56 reachable error variants hit (`diff/sample/COVERAGE.md`).

| Rust function (colada-engine 5a45cbd, `src/`) | Lean specification | theorems | status | Kani harness it relates to |
|---|---|---|---|---|
| math.rs:39 `U256::from_u64` | – (vectors `diff/vectors/math.U256.from_u64.jsonl`) | – | vectors, all outcomes hit | – |
| math.rs:43 `U256::from_u128` | – (vectors `diff/vectors/math.U256.from_u128.jsonl`) | – | vectors, all outcomes hit | – |
| math.rs:47 `U256::from_limbs_le` | – (vectors `diff/vectors/math.U256.from_limbs_le.jsonl`) | – | vectors, all outcomes hit | – |
| math.rs:61 `U256::checked_add` | – (vectors `diff/vectors/math.U256.checked_add.jsonl`) | – | vectors, all outcomes hit | u256_add_and_double_carry_overflow |
| math.rs:95 `U256::checked_mul_u64` | – (vectors `diff/vectors/math.U256.checked_mul_u64.jsonl`) | – | vectors, all outcomes hit | – |
| math.rs:175 `U256::div_ceil_bounded` | – (vectors `diff/vectors/math.U256.div_ceil_bounded.jsonl`) | – | vectors, all outcomes hit | u256_top_limb_division_ceil_and_zero_denominator; kani3 div_rem_* (timed out) |
| math.rs:184 `U256::try_u64` | – (vectors `diff/vectors/math.U256.try_u64.jsonl`) | – | vectors, all outcomes hit | authenticated_cap_and_u256_narrowing_full_limbs |
| math.rs:192 `mul_q64_floor` | – (vectors `diff/vectors/math.mul_q64_floor.jsonl`) | – | vectors, all outcomes hit | q64_floor_ceil_bounded_product, q64_narrowing_boundary_floor_ceil_split |
| math.rs:204 `mul_q64_ceil` | – (vectors `diff/vectors/math.mul_q64_ceil.jsonl`) | – | vectors, all outcomes hit | same |
| math.rs:221 `compose_confidence_bps` | – (vectors `diff/vectors/math.compose_confidence_bps.jsonl`) | – | vectors, all outcomes hit | confidence_rounding_matches_symmetric_breaker_band_k* |
| math.rs:240 `compose_dispersion_bps` | – (vectors `diff/vectors/math.compose_dispersion_bps.jsonl`) | – | vectors, all outcomes hit | composed_dispersion_nondecreasing_* |
| math.rs:267 `AuthenticatedQuoteCap::from_authenticated_parent` | – (vectors `diff/vectors/math.AuthenticatedQuoteCap.from_authenticated_parent.jsonl`) | – | vectors, all outcomes hit | – |
| math.rs:297 `checked_price_bounds` | – (vectors `diff/vectors/math.checked_price_bounds.jsonl`) | – | vectors, all outcomes hit | conversion_validation_precedence |
| math.rs:310 `quote_e6_floor_wide` | – (vectors `diff/vectors/math.quote_e6_floor_wide.jsonl`) | – | vectors, all outcomes hit | collateral_fractional_value_haircut_and_impairment_k*_d*; kani3 quote floor (timed out) |
| math.rs:346 `atoms_debit_ceil_wide` | – (vectors `diff/vectors/math.atoms_debit_ceil_wide.jsonl`) | – | vectors, all outcomes hit | collateral_inverse_fractional_rounding_debit_k*_d*; kani3 debit/payout (timed out) |
| math.rs:355 `atoms_payout_floor_wide` | – (vectors `diff/vectors/math.atoms_payout_floor_wide.jsonl`) | – | vectors, all outcomes hit | collateral_inverse_fractional_rounding_k*_d*_payout |
| math.rs:364 `credited_quote_e6_wide` | – (vectors `diff/vectors/math.credited_quote_e6_wide.jsonl`) | – | vectors, all outcomes hit | collateral_fractional_value_haircut_and_impairment_k*_d* |
| math.rs:376 `cap_quote_wide` | – (vectors `diff/vectors/math.cap_quote_wide.jsonl`) | – | vectors, all outcomes hit | authenticated_cap_and_u256_narrowing_full_limbs |
| math.rs:387 `open_pre_haircut_requirement` | – (vectors `diff/vectors/math.open_pre_haircut_requirement.jsonl`) | – | vectors, all outcomes hit | open_allocation_availability_and_narrowing_precedence_* |
| math.rs:412 `final_debit_partition` | – (vectors `diff/vectors/math.final_debit_partition.jsonl`) | – | vectors, all outcomes hit | final_debit_partition_exact_cover_and_wide_clamp_*; kani3 partition backed/conserves (timed out) |
| math.rs:450 `displayed_subatom_impairment_bound_quote_e6` | – (vectors `diff/vectors/math.displayed_subatom_impairment_bound_quote_e6.jsonl`) | – | vectors, all outcomes hit | collateral_fractional_value_haircut_and_impairment_k*_d* |
| math.rs:460 `identity_price_bounds_by_address_equality` | – (vectors `diff/vectors/math.identity_price_bounds_by_address_equality.jsonl`) | – | vectors, all outcomes hit | identity_quote_exact, identity_inverse_exact_* |
| math.rs:490 `funded_net_and_capped` | – (vectors `diff/vectors/math.funded_net_and_capped.jsonl`) | – | vectors, all outcomes hit | funded_net_respects_caps, funded_mixed_price_and_half_index_signed_floor, debit_only_fractional_funding_rounds_against_payer |
| math.rs:546 `secure_reference_step` | – (vectors `diff/vectors/math.secure_reference_step.jsonl`) | – | vectors, all outcomes hit | secure_reference_frozen_and_zero_elapsed, secure_reference_nonzero_elapsed_rate_and_step_cap_* |
| math.rs:589 `secure_fill` | – (vectors `diff/vectors/math.secure_fill.jsonl`) | – | vectors, all outcomes hit | – |
| math.rs:613 `checked_secure_fill` | – (vectors `diff/vectors/math.checked_secure_fill.jsonl`) | – | vectors, all outcomes hit | secure_fill_checked_directional_rounding_bounds_* |
| math.rs:629 `secure_breaker_allows_open` | – (vectors `diff/vectors/math.secure_breaker_allows_open.jsonl`) | – | vectors, all outcomes hit | confidence_rounding_matches_symmetric_breaker_band_k* |
| funding.rs:26 `clamp_funding_premium_q32` | – (vectors `diff/vectors/funding.clamp_funding_premium_q32.jsonl`) | – | vectors, all outcomes hit | funding_rate_deadband_and_cap |
| funding.rs:39 `div_i128_trunc_toward_zero` | – (vectors `diff/vectors/funding.div_i128_trunc_toward_zero.jsonl`) | – | vectors, all outcomes hit | – |
| funding.rs:49 `funding_rate_q64_64_from_premium_q32` | – (vectors `diff/vectors/funding.funding_rate_q64_64_from_premium_q32.jsonl`) | – | vectors, all outcomes hit | funding_rate_deadband_and_cap |
| funding.rs:59 `funding_index_step_q64_64` | – (vectors `diff/vectors/funding.funding_index_step_q64_64.jsonl`) | – | vectors, all outcomes hit | funding_index_carry_reconstructs_numerator_t*, funding_index_partitioned_accrual_matches_single_step_*, funding_index_zero_elapsed_identity, funding_slot_advancement; kani3 step invariant (timed out) |
| funding.rs:105 `funding_pnl_for_signed_size_values` | – (vectors `diff/vectors/funding.funding_pnl_for_signed_size_values.jsonl`) | – | vectors, all outcomes hit | funding_pnl_floor_remainder_canonical, funding_long_idle_pnl_bounded |
| funding.rs:141 `div_i128_floor` | – (vectors `diff/vectors/funding.div_i128_floor.jsonl`) | – | vectors, all outcomes hit | – |
| funding.rs:156 `price_pnl_for_quote_notional` | – (vectors `diff/vectors/funding.price_pnl_for_quote_notional.jsonl`) | – | vectors, all outcomes hit | price_pnl_one_directional_rounding |
| margin.rs:19 `initial_margin_requirement` | – (vectors `diff/vectors/margin.initial_margin_requirement.jsonl`) | – | vectors, all outcomes hit | margin_requirement_boundaries |
| margin.rs:28 `margin_requirement_ceil` | – (vectors `diff/vectors/margin.margin_requirement_ceil.jsonl`) | – | vectors, all outcomes hit | margin_requirement_is_ceiling_200/500, margin_requirement_monotone_notional |
| margin.rs:37 `validate_requested_initial_margin` | – (vectors `diff/vectors/margin.validate_requested_initial_margin.jsonl`) | – | vectors, all outcomes hit | margin_requested_current_policy |
| margin.rs:46 `margin_pair_admissible` | – (vectors `diff/vectors/margin.margin_pair_admissible.jsonl`) | – | vectors, all outcomes hit | baseline_margin_pair_preserved |
| margin.rs:63 `is_margin_pair_admissible` | – (vectors `diff/vectors/margin.is_margin_pair_admissible.jsonl`) | – | vectors, all outcomes hit | invalid_margin_pairs_fail_closed, tier1_requires_strict_oracle_bounds_and_template |
| solvency.rs:25 `LedgerView::free_user_atoms_total` | – (vectors `diff/vectors/solvency.LedgerView.free_user_atoms_total.jsonl`) | – | vectors, all outcomes hit | ledger_partition_equals_recognized_atoms, ledger_rejects_underbacked_or_overflowed_partition, vault_donation_does_not_create_free_claims |
| discovery.rs:20 `live_point_cap` | – (vectors `diff/vectors/discovery.live_point_cap.jsonl`) | – | vectors, all outcomes hit | – |
| discovery.rs:23 `live_point_market_cap` | – (vectors `diff/vectors/discovery.live_point_market_cap.jsonl`) | – | vectors, all outcomes hit | – |
| discovery.rs:28 `sampled_caps` | – (vectors `diff/vectors/discovery.sampled_caps.jsonl`) | – | vectors, all outcomes hit | point_caps_monotone_and_ordered |
| discovery.rs:35 `secure_caps` | – (vectors `diff/vectors/discovery.secure_caps.jsonl`) | – | vectors, all outcomes hit | point_caps_monotone_and_ordered |
| discovery.rs:39 `point_caps` | – (vectors `diff/vectors/discovery.point_caps.jsonl`) | – | vectors, all outcomes hit | point_caps_monotone_and_ordered |
| discovery.rs:48 `sampled_floor_usdc` | – (vectors `diff/vectors/discovery.sampled_floor_usdc.jsonl`) | – | vectors, all outcomes hit | sampled_floor_conversion_rounds_down |
| discovery.rs:94 `span` | – (vectors `diff/vectors/discovery.span.jsonl`) | – | vectors, all outcomes hit | – |
| discovery.rs:100 `meet` | – (vectors `diff/vectors/discovery.meet.jsonl`) | – | vectors, all outcomes hit | – |
| discovery.rs:109 `overlap` | – (vectors `diff/vectors/discovery.overlap.jsonl`) | – | vectors, all outcomes hit | sampled_support_requires_120s_common_overlap |
| discovery.rs:132 `depth_multiple_bps` | – (vectors `diff/vectors/discovery.depth_multiple_bps.jsonl`) | – | vectors, all outcomes hit | depth_budget_single_row_no_greater_than_multirow |
| discovery.rs:141 `depth_budget` | – (vectors `diff/vectors/discovery.depth_budget.jsonl`) | – | vectors, all outcomes hit | depth_budget_bounded_by_policy_cap |
| discovery.rs:146 `floor_cap` | – (vectors `diff/vectors/discovery.floor_cap.jsonl`) | – | vectors, all outcomes hit | robust_cap_tightens_with_deviation_and_safety, zero_floor_or_zero_cap_parameters_rejected |
| discovery.rs:167 `closeout_notional_cap` | – (vectors `diff/vectors/discovery.closeout_notional_cap.jsonl`) | – | vectors, all outcomes hit | zero_floor_or_zero_cap_parameters_rejected |
| discovery.rs:182 `validate_live_notional` | – (vectors `diff/vectors/discovery.validate_live_notional.jsonl`) | – | vectors, all outcomes hit | live_notional_rejects_above_any_cap |

## Not reachable from outside the crate

All 54 public functions are reachable. The private helpers below are not; each is exercised only
through the public functions listed.

| private item | reached through |
|---|---|
| `math.rs:51 U256::compare` | `cap_quote_wide`, `final_debit_partition`, `secure_fill`, `checked_secure_fill`, `div_ceil_bounded` |
| `math.rs:75 U256::checked_sub`, `:126 U256::div_rem_bounded`, `:122 U256::bit` | `div_ceil_bounded` (any 256-bit operands), floor paths of `quote_e6_floor_wide`, `atoms_payout_floor_wide`, `credited_quote_e6_wide`, `secure_fill` |
| `math.rs:109 U256::checked_mul_u128`, `:115 U256::checked_shl_64` | `mul_q64_floor/ceil`, `quote_e6_floor_wide`, debit/payout, `displayed_subatom_impairment_bound_quote_e6` |
| `math.rs:287 collateral_scale` | every function taking `collateral_decimals` |
| `math.rs:326 atom_ratio_wide` | `atoms_debit_ceil_wide`, `atoms_payout_floor_wide` |
| `math.rs:482 funded_signed_floor` | `funded_net_and_capped` |
| `math.rs:556 secure_reference_step_at` | `secure_reference_step` (rate fixed at 200 bps/h) |
| `math.rs:633 secure_breaker_allows_open_sides` | `secure_breaker_allows_open` (`both_sides = true`; the one-sided branch is dead code in the public API) |
| `discovery.rs:11 bad` | every `InvalidInput` |

`PriceBoundsQ64` has private fields: it can only be built by `checked_price_bounds` or
`identity_price_bounds_by_address_equality`, so every function taking it sees `0 < p_lo ≤ p_hi`.

## Error variants that exist on a path but can never be returned

Read from the Rust and confirmed by the vectors (never hit, and the closed form below matches
every vector). These are candidate Lean theorems ("this error is unreachable").

| function | variant on the path | why it cannot occur |
|---|---|---|
| `U256::div_ceil_bounded` (via `div_rem_bounded`, math.rs:154) | `U256Overflow` (remainder top bit before a shift) | if `d ≤ 2^255` the remainder stays `< d ≤ 2^255`; if `d > 2^255`, `n >> k < 2^255` for every `k ≥ 1`, so no subtraction happens before the last bit. 3,940 vectors with `d ≥ 2^255` all return `ceil(n/d)` |
| `U256::div_ceil_bounded` (math.rs:180) | `U256Overflow` from `quotient + 1` | quotient = 2^256 − 1 forces `d = 1`, remainder 0 |
| `mul_q64_floor/ceil` | `U256Overflow` | `l·r < 2^256`; the ceil `+1` is at most `2^192` |
| `compose_confidence_bps` | `U256Underflow` (both `checked_sub`) | guarded by `lower ≤ point ≤ upper` above |
| `compose_dispersion_bps` | `U256Overflow` | `u16·u16 + 9,999 + 2·u16 < 2^64` |
| `quote_e6_floor_wide`, `credited_quote_e6_wide` | `U256Overflow` | `atoms·p·10^6 < 2^212` |
| `atoms_debit_ceil_wide/payout` | `U256Overflow`, `ZeroDenominator` | `p·10^6 < 2^148`, `p ≠ 0` checked first |
| `open_pre_haircut_requirement` | `ZeroPrice`, `OutOfEnvelope` | `p_lo > 0` by construction; requirement `< 2^65`, so `q·scale < 2^95` |
| `final_debit_partition` | `ZeroPrice`, `OutOfEnvelope`, `InvalidNarrowing`, `U256Underflow` | `p_lo > 0`; `loss < 2^64`; fully covered ⇒ `theo ≤ eligible < 2^64`; `covered ≤ loss` by the cap |
| `checked_secure_fill` | `U256Overflow`, `ZeroDenominator` | `s·x < 2^192`; divisors `max(p,1)` and `2^32` |
| `funding_rate_q64_64_from_premium_q32` | `Overflow` | premium clamped to ±128,848,800 before `<< 32` |
| `funding_index_step_q64_64` | `Overflow` in `delta·9000` and in the subtraction | `|delta·9000| ≤ |numerator|` |
| `funding_pnl_for_signed_size_values` | `Overflow` in `pnl·2^64`, `remainder` range | `|pnl| < 2^63`; floor remainder in `[0, 2^64)` |
| `div_i128_floor` | `Overflow` from `quotient − 1` | needs `quotient = i128::MIN` with nonzero remainder |
| `margin_requirement_ceil` | first two `Overflow` (`checked_mul`, `checked_add`) | `u64·u16 + 9,999 < 2^128`; only the `u64` narrowing fails |
| `floor_cap` | `Overflow` from the two `checked_div` | divisors checked nonzero first |
| `closeout_notional_cap` | `Overflow` from `checked_mul` | `u64·u16 < 2^128`; only the narrowing fails |
| `validate_live_notional` | `Overflow` from its own `checked_mul` | same; `Overflow` is still reachable through `closeout_notional_cap` |

## Open

Nothing is claimed as proven by this lane. Properties checked on the full vectors by
`diff/formula_check.py` (a Python model, run with `python3 -I diff/formula_check.py`; 0 mismatches
at engine 5a45cbd), handed to the Lean lanes as targets:

- `div_ceil_bounded(n, d) = ceil(n/d)` for every `n, d < 2^256`, `d ≠ 0` (20,000 vectors, 3,940 with `d ≥ 2^255`).
- `mul_q64_floor/ceil` exact; `InvalidNarrowing` iff the result `≥ 2^128`.
- quote floor, debit ceil, payout floor, credited, open requirement: the closed forms of the earlier draft (`quoteFloor`, `debitCeil`, `payoutFloor`, `credited`, `openRequired`), plus `OutOfEnvelope ⇔ q·scale ≥ 2^192` for debit/payout.
- `final_debit_partition` equals the draft `finalDebit` and satisfies its L4 (covered + uncovered = loss, debited ≤ eligible, covered ≤ quoteFloor(debited), uncovered > 0 ⇒ debited = eligible); in the partial branch covered < loss strictly, so the `cap_quote_wide` cap never binds there.
- `secure_fill` equals the draft `secureFill` (buy saturates at `u64::MAX`; reachable in domain, e.g. large `x` with `p = 1`: 1,689 such vectors) and satisfies L8 (buy ≥ max(x, p), sell in `[1, min(x, p)]` for `x, p > 0`).
- `secure_reference_step` equals a closed form with three branches (to price / hold / clamp); for `ref_q32 ≤ P_MAX` it moves by at most 1 % (L9) and stays `≤ P_MAX`.
- `funding_index_step_q64_64` keeps `index·9000 + carry` exact and `|carry| < 9000` (L5).
- `funding_pnl_for_signed_size_values` equals the draft `fundingPnl` (floor by 2^64).
- L6 (chunked accrual = one accrual): a Python model of the step (equal to the Rust on all vectors) shows no mismatch on a 41 × 30 × 6 × 6 grid of (rate, carry, k1, k2), including MIXED-sign carry, so the draft's sign hypothesis may be unnecessary. Not proved.

## Axioms

None: this lane contains no Lean. The Rust generator has no dependency besides the engine.

## Differences found between the Rust and the earlier draft or the Kani statements

1. **Division error cases (draft L10, `div_rem_bounded_errors_only`).** The draft says the division fails with `U256Overflow` for `d ≥ 2^255` and states exactness only for `d < 2^255`. The Rust never returns `U256Overflow` from the division, and it is exact for every nonzero 256-bit denominator (see the table above). The statement to prove is the stronger one: `div_ceil_bounded n d = ok (ceil(n/d))` for all `d ≠ 0`, error iff `d = 0`.
2. **`secure_reference_step` panics outside `ref_q32 ≤ P_MAX`.** The draft's `refStep` (L9) takes `ref ≤ P_MAX` as a hypothesis and models no failure. The Rust has no such check: with `ref_q32 > P_MAX` it panics (`min > max` in `clamp`, math.rs:585, when `ref − delta > P_MAX`; or `attempt to multiply with overflow` in `ref_q32 * num`, math.rs:570, when `ref_q32 > u128::MAX / num`). Example vector: `r = {lifted: true, ref_q32: 945228797002606842953818353979, slot: 8628474613279768, unix: -268435457}, p = 17069736459245831626, slot = 8628474613279690, unix = -268429973, mode = Open` → panic. The step preserves `ref_q32 ≤ P_MAX` (0 of 12,078 in-domain vectors leave it), so the precondition holds for every reference produced by the step; it is the caller's duty for the initial value. `SecureReferenceVNext` has public fields and `Default` (`ref_q32 = 0`, a fixed point: delta is 0, so under `Fresh` the step holds and under `Open` it clamps back to 0, whatever the price).
3. **`refStep` drops the hold branch.** In `Fresh` mode with `delta = 0` and the price outside `[ref, ref]` the Rust returns `r` unchanged, slot and unix included (math.rs:583), so elapsed time keeps accruing; in every other non-frozen branch slot and unix advance to the max. The draft's `refStep` models only the reference value and is silent on this; a Lean spec of the full struct must keep the three branches.
4. **`secure_breaker_allows_open` panics outside the domain too** (`pq.abs_diff(ref)·10,000` or `500·ref_q32` overflow, math.rs:635) when `|p·2^32 − ref_q32| > (2^128 − 1)/10,000` (about 2^114.7) or `ref_q32 > (2^128 − 1)/500`; 954 vectors. No panic with `ref_q32 ≤ P_MAX`.
5. **`secure_fill` vs draft `secureFill`.** The draft divides by `p`; the Rust divides by `max(p, 1)` and the buy side saturates at `u64::MAX` (`unwrap_or`) instead of failing. Equal on all vectors with `x, p > 0` once the saturation is added.
6. **Line numbers.** The draft cites the program's line numbers (≈ 22 higher in `math.rs`); this table uses the public crate's.
