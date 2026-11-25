# The engine's written contract, clause by clause

Source: `colada-engine/spec.md` ("Numerical contract"), engine commit 5a45cbd. Every sentence
that states a unit, a range, a bound, a rounding direction, an error condition, an identity,
an invariant or an ordering is one row; purely descriptive sentences are listed as
`descriptive`. Clause ids are `<section>.<n>`.

Theorems are named with the file they live in (`ColadaEngine/Proofs/…`, abbreviated
`Proofs/…`). `SpecMapSA.*` theorems are in `Proofs/SpecMapSA.lean` and
`Proofs/SpecMapSA2.lean`; they were written for the rows they cite. Every theorem is about the
executable specification of `ColadaEngine/Spec` that the differential test runs against the Rust.
"Rust types" as a hypothesis means: each argument lies in the range of its Rust parameter type
(`u64`, `u128`, `i64`, …), which the Rust signature enforces.

Status vocabulary: `proven` (a theorem states the clause), `proven under a stated hypothesis`,
`weaker theorem only`, `no theorem`, `descriptive`, `differs: see lane result`.

## Preamble

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Intro.1 | The contract covers `math`, `funding`, `margin`, `discovery`, `solvency`. | modules | – | descriptive |
| Intro.2 | The source and the conformance vectors define exact integer behavior; the document states units, rounding and bounds. | – | – | descriptive |
| Intro.3 | Sections without a module name describe `math`. | – | – | descriptive |

## Units

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Units.1 | Quote amount: `QuoteE6 = u64`, quote units × 10^6. | `QuoteE6` (math.rs:6) | – (`QuoteE6.InRange`, `Spec/Basic.lean`) | descriptive |
| Units.2 | `U256` is four little-endian `u64` limbs. | `U256` (math.rs:33) | `fromLimbsLe_refines`, `U256.toNat_lt` (`Proofs/U256.lean`) | proven |
| Units.3 | Collateral amount: raw token atoms (`u64`); decimals `d` in 6..=9. | `collateral_scale` (math.rs:287) | `scale_cases`, `conversions_invalid_decimals` (`Proofs/Rounding.lean`) | proven |
| Units.4 | Collateral price: `PriceQ64 = u128`, quote per whole token, Q64.64. | `PriceQ64` | – | descriptive |
| Units.5 | Price interval: `0 < p_lo <= p_hi`, built by `checked_price_bounds`. | `checked_price_bounds` (math.rs:297) | `checkedPriceBounds_ok_iff` (`Proofs/Rounding.lean`), `checkedPriceBounds_errors` (`Proofs/KaniSrc.lean`), `identity_bounds_checked` (`Proofs/Identity.lean`) | proven |
| Units.6 | Funding checkpoint/index: `i128`, signed Q64.64. | `funding.rs` | – | descriptive |
| Units.7 | Position size: `i64`, signed quote notional. | – | – | descriptive |
| Units.8 | Reference price: `u128`, Q32.32 (`SECURE_ONE_Q32 = 2^32`). | `SECURE_ONE_Q32` | – (`Q32 = 2^32`, `Spec/Basic.lean`) | descriptive |
| Units.9 | Confidence / dispersion: `u16`, basis points. | `compose_*_bps` (math.rs:221, :240) | `composeConfidenceBps_ok_iff`, `composeDispersionBps_eq` (`Proofs/Compose.lean`) | proven |
| Units.10 | Errors are `MathError` variants. | `MathError` | – | descriptive |
| Units.11 | Invalid `d` returns `InvalidDecimals`. | every `d`-taking function | `conversions_invalid_decimals` (`Proofs/Rounding.lean`), `openPreHaircutRequirement_invalid_decimals` (`Proofs/KaniSrc.lean`), `identity_decimals_iff` (`Proofs/Identity.lean`), `SpecMapSA.invalidDecimals_rest` (credit, display bound, partition) | proven |
| Units.12 | A zero price returns `ZeroPrice`. | price-taking functions | `conversions_zero_price` (`Proofs/Rounding.lean`), `mulQ64Floor_eq`/`mulQ64Ceil_eq` (`Proofs/Q64.lean`), `checkedPriceBounds_errors`, `SpecMapSA.creditedQuoteE6Wide_zero_price`, `SpecMapSA.composeConfidenceBps_zero` | differs: see lane result |
| Units.13 | A `U256` result that does not fit `u64` returns `InvalidNarrowing`. | `U256::try_u64` (math.rs:184) | `tryU64_refines` (`Proofs/U256.lean`), `composeConfidenceBps_narrowing_iff` (`Proofs/Compose.lean`), `checkedFill_buy_closed` (`Proofs/Secure.lean`) | proven |

## Arithmetic

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Arithmetic.1 | `mul_q64_floor(a, b) = floor(a·b / 2^64)`. | math.rs:192 | `mulQ64Floor_eq`, `mulQ64Floor_refines` (`Proofs/Q64.lean`) | proven under a stated hypothesis: operands are `u128` (Rust types) |
| Arithmetic.2 | `mul_q64_ceil` rounds up when the low 64 bits of the product are nonzero. | math.rs:204 | `mulQ64Ceil_eq`, `mulQ64_ceil_eq_floor_iff`, `mulQ64_brackets_exact` (`Proofs/Q64.lean`) | proven under a stated hypothesis: operands are `u128` |
| Arithmetic.3 | Both reject a zero operand. | math.rs:192, :204 | `mulQ64Floor_eq`, `mulQ64Ceil_eq` | proven |
| Arithmetic.4 | Both reject a result above `u128::MAX`. | math.rs:192, :204 | `mulQ64Floor_eq`, `mulQ64Ceil_eq`, `mulQ64_boundary_floor_ok_ceil_refused` | proven |
| Arithmetic.5 | `U256::div_ceil_bounded` rounds up. | math.rs:175 | `divCeilBounded_eq`, `divCeilBounded_refines`, `ceilDiv_eq` (`Proofs/U256.lean`) | proven |
| Arithmetic.6 | `div_ceil_bounded` rejects a zero denominator. | math.rs:175 | `divCeilBounded_eq` | proven |
| Arithmetic.7 | `checked_add` rejects overflow. | math.rs:61 | `checkedAdd_refines` | proven |
| Arithmetic.8 | `checked_mul_u64` rejects overflow. | math.rs:95 | `checkedMulU64_refines` | proven |
| Arithmetic.9 | `compose_dispersion_bps(a, b) = a + b + ceil(a·b / 10_000)`. | math.rs:240 | `composeDispersionBps_eq` (`Proofs/Compose.lean`) | proven under a stated hypothesis: `a`, `b` are `u16` |
| Arithmetic.10 | Dispersion results above 10_000 return `OutOfEnvelope`. | math.rs:240 | `composeDispersionBps_error_iff` | proven |
| Arithmetic.11 | `compose_confidence_bps(point, lo, hi) = ceil(max(point−lo, hi−point)·10_000 / point)`. | math.rs:221 | `composeConfidenceBps_eq`, `composeConfidenceBps_covers`, `composeConfidenceBps_least` (`Proofs/Compose.lean`) | proven |
| Arithmetic.12 | It requires `0 < lo <= point <= hi`. | math.rs:221 | `composeConfidenceBps_inverted_iff`, `SpecMapSA.composeConfidenceBps_zero` | proven |
| Arithmetic.13 | It requires a result that fits `u16`. | math.rs:221 | `composeConfidenceBps_envelope_iff`, `composeConfidenceBps_narrowing_iff`, `composeConfidenceBps_ok_iff` | proven |

## Collateral

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Collateral.1 | `quote_e6_floor_wide(atoms, p, d) = atoms·p·10^6 / (s·2^64)`, rounded down. | math.rs:310 | `quoteE6FloorWide_eval`, `quoteE6FloorWide_rounds_down` (`Proofs/Rounding.lean`) | proven under a stated hypothesis: `atoms` `u64`, `p` `u128` (Rust types) |
| Collateral.2 | `atoms_debit_ceil_wide(q, p, d) = q·s·2^64 / (p·10^6)`, rounded up. | math.rs:346 | `atomsDebitCeilWide_eval`, `atomsDebitCeilWide_rounds_up` | proven under a stated hypothesis: `q·s < 2^192` (otherwise `OutOfEnvelope`, Collateral.7) |
| Collateral.3 | `atoms_payout_floor_wide(q, p, d) = q·s·2^64 / (p·10^6)`, rounded down. | math.rs:355 | `atomsPayoutFloorWide_eval`, `atomsPayoutFloorWide_rounds_down` | proven under a stated hypothesis: `q·s < 2^192` |
| Collateral.4 | `credited_quote_e6_wide(atoms, p_lo, d) = quote_e6_floor_wide(atoms, p_lo, d)·5000/10_000`, rounded down. | math.rs:364 | `creditedQuoteE6Wide_eval`, `creditedQuoteE6Wide_half`, `creditedQuoteE6Wide_rounds_down` | proven |
| Collateral.5 | `displayed_subatom_impairment_bound_quote_e6(bounds, d) = p_hi·10^6 / (s·2^64)`, rounded up. | math.rs:450 | `displayedSubatomImpairmentBoundQuoteE6_eval`, `_bounds` (`Proofs/Partition.lean`) | proven |
| Collateral.6 | Debits round against the payer and payouts against the receiver. | math.rs:346, :355 | `atomsDebitCeilWide_least`, `atomsPayoutFloorWide_greatest`, `debit_sub_payout` (`Proofs/Rounding.lean`); `limb_debit_always_covers`, `limb_payout_never_overpays` (`Proofs/ConvertRefines.lean`) | proven |
| Collateral.7 | Overflow of the atom-conversion numerator returns `OutOfEnvelope`. | math.rs:336 | `atomRatioWide_outOfEnvelope`, `atomsDebitCeilWide_outOfEnvelope`, `atomsPayoutFloorWide_outOfEnvelope` | proven |
| Collateral.8 | `cap_quote_wide(v, cap)` returns `min(v, cap)` as `u64`. | math.rs:376 | `capQuoteWide_eq_min` (`Proofs/Rounding.lean`), `capQuoteWide_refines` | proven under a stated hypothesis: `cap` is `u64` (Rust type) |
| Collateral.9 | `AuthenticatedQuoteCap` is a plain wrapper and does not authenticate its value. | math.rs:264-270 | `capQuoteWideAuth_eq_min` (`Proofs/Identity.lean`) | proven |
| Collateral.10 | `open_pre_haircut_requirement` computes the pre-haircut quote `ceil(im·10_000/5000)`, then its atom debit at `p_lo`. | math.rs:387 | `openPreHaircutRequirement_eval`, `_ok`, `_exact` (`Proofs/Rounding.lean`) | proven |
| Collateral.11 | Its errors take this order: decimals, conversion overflow, narrowing to `u64`, then `InsufficientFreeAtoms` when the debit exceeds `free`. | math.rs:387 | `openPreHaircutRequirement_invalid_decimals` (`Proofs/KaniSrc.lean`), `openPreHaircutRequirement_eval`, `two_im_scale_lt` (conversion overflow cannot occur for a `u64` `im`) | proven under a stated hypothesis: `0 < p_lo <= u128::MAX` (every `PriceBoundsQ64` built by the module) |
| Collateral.12 | `final_debit_partition` computes the theoretical debit of `loss` at `p_lo`. | math.rs:412 | `finalDebitPartition_ok` (`Proofs/Partition.lean`) | proven |
| Collateral.13 | If it fits within `eligible`, the whole loss is covered. | math.rs:412 | `finalDebitPartition_ok`, `finalDebitPartition_uncovered_zero_iff` | proven |
| Collateral.14 | Otherwise `eligible` atoms are debited and the covered loss is `min(quote_e6_floor_wide(eligible, p_lo, d), loss)`. | math.rs:412 | `SpecMapSA.finalDebitPartition_short_covered` | proven under a stated hypothesis: `loss`, `eligible` `u64`, `p_lo` `u128` |
| Collateral.15 | `covered + uncovered = loss`. | math.rs:412 | `finalDebitPartition_conserves` | proven |
| Collateral.16 | The theoretical debit stays wide and is not narrowed. | math.rs:412 | `finalDebitPartition_ok` (the field is the exact ceiling, no `u64` bound) | proven |
| Collateral.17 | `identity_price_bounds_by_address_equality` returns `[2^64, 2^64]` only for two equal, nonzero mints with 6 decimals. | math.rs:460 | `identity_ok_iff` (`Proofs/Identity.lean`) | proven |

## Funded PnL

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| FundedPnl.1 | `funded_net_and_capped` requires `0 < |size| <= 2^44` and nonzero `entry`, `exit`; otherwise `OutOfEnvelope`. | math.rs:490 | `fundedNet_outOfEnvelope` (`Proofs/KaniSrc.lean`), `fundedNet_closed` (`Proofs/Funding.lean`) | proven |
| FundedPnl.2 | Price term `size·(exit − entry) / entry`, floored toward negative infinity. | math.rs:490 | `fundedNet_closed`, `fundedPriceLeg_floor` | proven |
| FundedPnl.3 | Funding term `|size|·|current − checkpoint| / 2^64`, floored toward negative infinity; negative when a long sees the index rise or a short sees it fall. | math.rs:490 | `fundedNet_closed`, `funding_sign`, `fundedFundingLeg_floor` | proven |
| FundedPnl.4 | With `credit = false` a positive funding term is dropped; debits remain. | math.rs:490 | `fundedNet_closed` | proven |
| FundedPnl.5 | Returns `(raw, capped)`, `raw = price + funding`, `capped = clamp(raw, −allocation, |size|)`. | math.rs:490 | `fundedNet_closed`, `fundedNet_caps` | proven |
| FundedPnl.6 | The caller supplies the allocation in quote-e6 units and owns any funding state. | – | – | descriptive |

## Reference price and execution

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Reference.1 | Constants: 200, 100, 400, 500, both sides, 5000, `u64::MAX·2^32`. | math.rs:518-526 | `SpecMapSA.secure_constants` (definitional: the Lean constants are the documented values) | proven |
| Reference.2 | `Frozen` returns `r` unchanged. | math.rs:556 | `referenceStepAt_frozen` (`Proofs/Secure.lean`) | proven |
| Reference.3 | Elapsed time is `min(max(unix − r.unix, 0)·1000, (slot − r.slot)·400)` ms, slot underflow saturating to zero. | math.rs:567-568 | `SpecMapSA.stepNum_eq_documented` | proven |
| Reference.4 | Band half-width `floor(ref · min(200·elapsed_ms, 100·3_600_000) / (10_000·3_600_000))`. | math.rs:569-570 | `SpecMapSA.stepNum_eq_documented` with `stepDelta` (`Proofs/Secure.lean`), `delta_rate_exact`, `delta_capped_exact` | proven |
| Reference.5 | At most 2 % per hour and at most 1 % per step. | math.rs:545 | `SpecMapSA.referenceStep_move_bounds`, `referenceStepAt_props` | proven under a stated hypothesis: `ref_q32 <= SECURE_P_MAX_Q32` (Reference.10) |
| Reference.6 | The band is `[ref − delta, min(ref + delta, SECURE_P_MAX_Q32)]`. | math.rs:571 | `referenceStepAt_unfold` (`Proofs/KaniSrc.lean`) | proven |
| Reference.7 | A price `p·2^32` inside the band replaces the reference. | math.rs:579 | `referenceStepAt_unfold`, `referenceStep_moves_exactly` | proven |
| Reference.8 | Outside it, `Fresh` with `delta = 0` returns `r` unchanged; otherwise the reference is clamped to the band. | math.rs:582-585 | `referenceStepAt_unfold` | proven |
| Reference.9 | Updated states keep `lifted` and set `slot`, `unix` to the maximum of old and new. | math.rs:573-578 | `referenceStepAt_unfold`, `referenceStepAt_props` | proven |
| Reference.10 | Callers must keep `ref_q32 <= SECURE_P_MAX_Q32`; the helpers do not validate it. | math.rs:556 | `stepPanics_never`, `stepPanics_above`, `referenceStepAt_le_pmax` (`Proofs/Secure.lean`) | proven |
| Reference.11 | `checked_secure_fill` uses `s = max(p·2^32, ref)` for buys and `min` for sells. | math.rs:612 | `checkedFill_buy_eq`, `checkedFill_sell_eq` (`Proofs/KaniSrc.lean`) | proven |
| Reference.12 | Buys return `ceil(max(ceil(s·x/p), s) / 2^32)`. | math.rs:612 | `checkedFill_buy_eq` | proven |
| Reference.13 | Sells return `max(floor(min(floor(s·x/p), s) / 2^32), 1)`. | math.rs:612 | `checkedFill_sell_eq` | proven |
| Reference.14 | The division uses `max(p, 1)`; `p·2^32` keeps the original `p`. | math.rs:612 | `checkedFill_buy_closed`, `checkedFill_sell_closed` (`Proofs/Secure.lean`) | proven |
| Reference.15 | Overflow and narrowing return an error. | math.rs:612 | `checkedFill_buy_closed`, `checkedFill_sell_closed` | proven |
| Reference.16 | `secure_fill` computes the same bounds but saturates: buys `u64::MAX`, sells 1. | math.rs:582 | `fill_buy_closed`, `fill_sell_closed`, `fill_eq_checked`, `checkedFill_sell_in_range` | proven |
| Reference.17 | `secure_breaker_allows_open(p, ref, buy)` iff `|p·2^32 − ref|·10_000 <= 500·ref`, both sides. | math.rs:625 | `breakerAllowsOpen_iff` (`Proofs/Secure.lean`) | proven |

## Funding (`funding`)

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Funding.1 | Premiums are signed Q32.32 (`i64`); rates and indices signed Q64.64 (`i128`), a rate per 9,000 slots. | funding.rs:9 | – (`UNIT_SLOTS`, `Spec/Funding.lean`) | descriptive |
| Funding.2 | One bp is `floor(2^32/10_000)` in Q32.32 and `floor(2^64/10_000)` in Q64.64. | funding.rs:12-14 | `rate_consts` (`Proofs/Funding.lean`), `rateCap_eq` (`Spec/Funding.lean`) | proven |
| Funding.3 | Errors are `FundingError`. | funding.rs:4 | – | descriptive |
| Funding.4 | `clamp_funding_premium_q32(p)` is 0 when `|p|` is below 5 bps, otherwise `p` clamped to ±300 bps. | funding.rs:26 | `SpecMapSA.clampPremium_eq` | proven under a stated hypothesis: `p` is `i64` |
| Funding.5 | `funding_rate_q64_64_from_premium_q32(p) = clamp(clamped(p)·2^32 / 8, ±10 bps)`, truncated toward zero. | funding.rs:49 | `fundingRate_closed`, `fundingRate_props`, `rateClosed_*` (`Proofs/Funding.lean`) | proven under a stated hypothesis: `p` is `i64` |
| Funding.6 | With `slots = 0` the index step returns the inputs and `changed = false`. | funding.rs:59 | `indexStep_zero` | proven |
| Funding.7 | Otherwise `n = rate·slots + rem`, `delta = trunc(n/9_000)`, new remainder `n − delta·9_000`, index `+ delta`, slot `+ slots`. | funding.rs:59 | `indexStep_closed` | proven |
| Funding.8 | The remainder carries the truncated part into the next step. | funding.rs:59 | `indexStep_invariant` | proven |
| Funding.9 | At a constant rate, from `|rem| < 9_000`, two consecutive steps equal one step over the sum when no step overflows. | funding.rs:59 | `indexStep_split`, `indexChain_eq_single` | proven under a stated hypothesis: the index is `i128` and the single step over the sum succeeds |
| Funding.10 | The function does not validate the supplied remainder. | funding.rs:59 | – | descriptive |
| Funding.11 | `funding_pnl_for_signed_size_values` with zero size returns `(0, carry)`. | funding.rs:105 | `SpecMapSA.fundingPnl_zero_size` | proven |
| Funding.12 | Otherwise `n = −size·(current − entry) + carry`, PnL `floor(n/2^64)`, new carry `n − pnl·2^64` in `[0, 2^64)`. | funding.rs:105 | `fundingPnl_closed`, `fundingPnl_exact` | proven |
| Funding.13 | A long pays when the index rises. | funding.rs:105 | `SpecMapSA.fundingPnl_direction` | proven under a stated hypothesis: the carry is `u64` |
| Funding.14 | The PnL must fit `i64`. | funding.rs:105 | `fundingPnl_closed` | proven |
| Funding.15 | `div_i128_floor` rounds toward negative infinity, `div_i128_trunc_toward_zero` toward zero; both reject a zero divisor and `i128::MIN / −1`. | funding.rs:39, :141 | `SpecMapSA.divFloor_is_floor`, `SpecMapSA.divFloor_ok_iff`, `SpecMapSA.divTrunc_is_trunc`, `SpecMapSA.div_refusals` (earlier: `divFloor_pos`, positive divisors only) | proven |
| Funding.16 | `price_pnl_for_quote_notional` rejects any zero argument with `InvalidInput`. | funding.rs:156 | `SpecMapSA.pricePnl_zero_args` | proven |
| Funding.17 | It returns `floor((exec − entry)·c / entry)`, `c = ±close_abs` by the sign of `position`, clamped above to `i64::MAX`; below `i64::MIN` is `Overflow`. | funding.rs:156 | `pricePnl_closed`, `pricePnl_floor` | proven under a stated hypothesis: `entry`, `exec` are `u64` |
| Funding.18 | Every intermediate uses checked arithmetic and returns `Overflow` otherwise. | funding.rs | `indexStep_closed`, `fundingPnl_closed`, `pricePnl_closed` | proven |

## Margin (`margin`)

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Margin.1 | Rates are basis points; errors are `MarginError`. | margin.rs:4 | – | descriptive |
| Margin.2 | `margin_requirement_ceil(notional, bps) = ceil(notional·bps/10_000)`; above `u64::MAX` is `Overflow`. | margin.rs:28 | `marginRequirementCeil_eq`, `_ceiling`, `_overflow_iff` (`Proofs/Margin.lean`) | proven under a stated hypothesis: `notional` `u64`, `bps` `u16` |
| Margin.3 | `initial_margin_requirement` is the same function. | margin.rs:19 | `initialMarginRequirement_eq` | proven |
| Margin.4 | Neither validates the rate. | margin.rs:19, :28 | `marginRequirementCeil_eq` (no rate-dependent refusal for any `u16` rate) | proven |
| Margin.5 | `validate_requested_initial_margin` accepts `requested >= market` up to 5,000 bps, and `requested = market` above it. | margin.rs:37 | `validateRequestedInitialMargin_ok_iff` | proven |
| Margin.6 | `margin_pair_admissible` is true for `(500, 250)`, and for `(200, 100)` when `0 < staleness <= 2` and `0 < confidence <= 100`. | margin.rs:46 | `marginPairAdmissible_iff` | proven |
| Margin.7 | `is_margin_pair_admissible` also requires `im <= 10_000`, `mm < im`, and for `(200, 100)` an enabled oracle and `template_version >= 1`. | margin.rs:63 | `isMarginPairAdmissible_iff`, `isMarginPairAdmissible_iff_marginPairAdmissible` | proven |

## Exposure caps (`discovery`)

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Discovery.1 | Amounts are quote units × 10^6; errors are `DiscoveryError`; cap pairs are `(position cap, market cap)`. | discovery.rs:4 | – | descriptive |
| Discovery.2 | `live_point_cap = 3·depth`, `live_point_market_cap = 10·depth`, saturating. | discovery.rs:20, :23 | `livePointCap_eq`, `livePointMarketCap_eq` (`Proofs/Discovery.lean`) | proven |
| Discovery.3 | `sampled_caps(floor) = (floor·1_000/10_000, floor·2_500/10_000)`, each product saturating at `u128::MAX` first. | discovery.rs:28 | `sampledCaps_eq`, `sampledCaps_saturated` | proven |
| Discovery.4 | `secure_caps(floor) = (25·floor, 35·floor)`, saturating. | discovery.rs:35 | `SpecMapSA.secureCaps_pointCaps` (definitional) | proven |
| Discovery.5 | `point_caps` is `secure_caps` when lifted, else `sampled_caps`. | discovery.rs:39 | `SpecMapSA.secureCaps_pointCaps` (definitional), `pointCaps_mono_ordered` | proven |
| Discovery.6 | `depth_multiple_bps(rows)` is 2,500 for a single row, else 10,000. | discovery.rs:132 | `depthMultipleBps_spec` | proven |
| Discovery.7 | `depth_budget(depth, multiple) = min(50_000·10^6, depth·multiple / 10_000)`. | discovery.rs:141 | `depthBudget_error_iff`, `depthBudget_full`, `depthBudget_le_cap` | differs: see lane result |
| Discovery.8 | `floor_cap(floor, deviation, safety) = floor·10_000 / deviation / safety`, each division rounding down. | discovery.rs:146 | `floorCap_eq`, `floorCap_ok` | differs: see lane result |
| Discovery.9 | `closeout_notional_cap(oi_bps, basis) = basis·oi_bps / 10_000`; zero is `InvalidConfig`. | discovery.rs:167 | `closeoutNotionalCap_eq` | differs: see lane result |
| Discovery.10 | `sampled_floor_usdc = floor(floor·lower_q64·10^6 / (10^decimals·2^64))`; requires `decimals <= 18`, a nonzero price, a numerator below `2^256`, a result fitting `u128`. | discovery.rs:48 | `sampledFloorUsdc_eq`, `sampledFloorUsdc_rounds_down` (a numerator of `2^256` or more already gives a result above `u128::MAX`) | proven under a stated hypothesis: `floor`, `lower_q64` are `u128` |
| Discovery.11 | `floor_cap` rejects a zero floor, deviation or safety factor. | discovery.rs:151 | `floorCap_errors` | proven |
| Discovery.12 | `validate_live_notional` accepts iff `0 < cap` and `post_abs <= cap`, `cap = min(2^44, policy_max, free_equity·kappa/10_000, closeout_notional_cap(oi, free_equity))`. | discovery.rs:182 | `validateLiveNotional_ok_iff` | differs: see lane result |
| Discovery.13 | Error order: `Overflow` (vault or closeout product, closeout cap above `u64::MAX`), `InvalidConfig` (zero closeout cap), then `BoundsExceeded`. | discovery.rs:182 | `validateLiveNotional_eq` | proven under a stated hypothesis: Rust types (`u16`, `u64`) |
| Discovery.14 | A `Support` is an optional `(start, end)` pair in seconds; `POINT` tags a current-point leg. | discovery.rs:91-93 | – | descriptive |
| Discovery.15 | `meet(a, b) = (max(start), min(end))`, unchecked; `None` is its identity. | discovery.rs:100 | `meet_none`, `meet_le`, `meet_point`, `meet_comm`, `meet_assoc` | proven |
| Discovery.16 | `overlap` ignores point legs and returns `POINT` when every leg is a point. | discovery.rs:109 | `SpecMapSA.overlap_all_points`, `SpecMapSA.overlap_nil` | differs: see lane result |
| Discovery.17 | The sampled rule applies when a non-point leg is flagged sampled and there is more than one non-point leg or at least one point leg. | discovery.rs:115 | `SpecMapSA.overlap_sampled`, `SpecMapSA.overlap_unsampled` (their hypotheses are this rule and its negation) | proven |
| Discovery.18 | Under it, an unsupported non-point leg, or a common interval shorter than 120 s or inverted, is `InvalidInput`. | discovery.rs:116-127 | `SpecMapSA.overlap_sampled` (earlier: `overlap_sampled_window`, the accepted side only) | proven |
| Discovery.19 | Without it, an unsupported non-point leg gives `None`; the raw `meet` is returned otherwise. | discovery.rs:116-128 | `SpecMapSA.overlap_unsampled` (earlier: `overlap_ok_cases`, a disjunction only) | proven |

## Free atoms (`solvency`)

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Solvency.1 | `free_user_atoms_total = recognized − (seed + allocated + backing + claims_payable)`, raw atoms. | solvency.rs:25 | `freeUserAtomsTotal_ok_iff`, `freeUserAtomsTotal_eq` (`Proofs/Solvency.lean`) | proven |
| Solvency.2 | A vault below `recognized`, or a nonfree total above `recognized`, returns `InvalidAccountData`. | solvency.rs:25 | `freeUserAtomsTotal_invalid_iff` | proven |
| Solvency.3 | Overflow of the nonfree sum returns `ArithmeticOverflow`. | solvency.rs:25 | `freeUserAtomsTotal_overflow_iff` | proven |
| Solvency.4 | Vault atoms above `recognized` are not counted. | solvency.rs:25 | `freeUserAtomsTotal_donation`, `freeUserAtomsTotal_le_vault` | proven |

## Boundary

| Id | Clause | Rust item | Theorem (file) | Status |
|---|---|---|---|---|
| Boundary.1 | No function validates a signer, account owner, price feed, token transfer or account layout. | all | – | descriptive |
| Boundary.2 | Changing a unit, rounding direction, constant, envelope, error variant or funding sign changes the contract and must update the document, the vectors and the harnesses. | – | – | descriptive |
