# Scope E: margin, solvency, discovery

Rust: `colada-engine` at `5a45cbd`, `src/margin.rs` (87 lines), `src/solvency.rs` (39), `src/discovery.rs` (205).
Lean: `ColadaEngine/Spec/{Margin,Solvency,Discovery}.lean` (executable models), `ColadaEngine/Proofs/{Margin,Solvency,Discovery}.lean` (theorems).

Conventions. Every Rust integer is a Lean `Nat` (`Int` for `i64`) holding the Rust value; each Rust `checked_*`, `saturating_*`, `as` cast, `try_from`, shift and `|` is reproduced against the width the Rust uses at that point, including checks that can never fire for in-range inputs (a theorem then shows they never fire). The Rust test vectors (`tests/margin.rs`, `tests/solvency.rs`, `tests/discovery.rs`) and the concrete Kani vectors are checked by `decide` at the end of each `Spec` file.

None of the functions in this range mutates state, and none swallows an error (`let _`, `.ok()`, `unwrap_or` do not occur). Saturating arithmetic occurs in `live_point_cap`, `live_point_market_cap`, `sampled_caps` and `secure_caps` and is modelled as `min (a * b) u128::MAX`.

## Coverage (every `fn`, `const`, `struct`, `enum`, `type` in the range)

| Rust item | Line | Lean |
|---|---|---|
| `enum MarginError { Overflow, InitialMarginOutOfRange }` | margin.rs:4 | `MarginError` |
| `const TIER0_INITIAL_MARGIN_BPS` | margin.rs:9 | `TIER0_INITIAL_MARGIN_BPS` |
| `const TIER0_MAINTENANCE_MARGIN_BPS` | margin.rs:10 | `TIER0_MAINTENANCE_MARGIN_BPS` |
| `const TIER1_INITIAL_MARGIN_BPS` | margin.rs:11 | `TIER1_INITIAL_MARGIN_BPS` |
| `const TIER1_MAINTENANCE_MARGIN_BPS` | margin.rs:12 | `TIER1_MAINTENANCE_MARGIN_BPS` |
| `const TIER1_TEMPLATE_VERSION_MIN` | margin.rs:13 | `TIER1_TEMPLATE_VERSION_MIN` |
| `const TIER1_MAX_STALENESS_SECS: i64` | margin.rs:14 | `TIER1_MAX_STALENESS_SECS : Int` |
| `const TIER1_MAX_CONFIDENCE_BPS` | margin.rs:15 | `TIER1_MAX_CONFIDENCE_BPS` |
| `fn initial_margin_requirement` | margin.rs:19 | `initialMarginRequirement` |
| `fn margin_requirement_ceil` | margin.rs:28 | `marginRequirementCeil` |
| `fn validate_requested_initial_margin` | margin.rs:37 | `validateRequestedInitialMargin` |
| `fn margin_pair_admissible` | margin.rs:46 | `marginPairAdmissible` |
| `fn is_margin_pair_admissible` | margin.rs:63 | `isMarginPairAdmissible` |
| `enum SolvencyError { InvalidAccountData, ArithmeticOverflow }` | solvency.rs:5 | `SolvencyError` |
| `struct LedgerView` (6 `u64` fields) | solvency.rs:14 | `LedgerView` |
| `fn LedgerView::free_user_atoms_total` | solvency.rs:25 | `LedgerView.freeUserAtomsTotal` |
| `enum DiscoveryError { InvalidInput, Overflow, InvalidConfig, BoundsExceeded }` | discovery.rs:4 | `DiscoveryError` |
| `fn bad` (private) | discovery.rs:11 | `Discovery.bad` |
| `const POINT_CAP_PARAMS: [u16; 4]` (private) | discovery.rs:15 | `POINT_CAP_PARAMS : Array Nat` |
| `const DEPTH_MULTIPLE_BPS` | discovery.rs:16 | `DEPTH_MULTIPLE_BPS` |
| `const SINGLE_ROW_MULTIPLE_BPS` | discovery.rs:17 | `SINGLE_ROW_MULTIPLE_BPS` |
| `const DEPTH_BUDGET_CAP` | discovery.rs:18 | `DEPTH_BUDGET_CAP` |
| `fn live_point_cap` | discovery.rs:20 | `livePointCap` |
| `fn live_point_market_cap` | discovery.rs:23 | `livePointMarketCap` |
| `fn sampled_caps` | discovery.rs:28 | `sampledCaps` |
| `fn secure_caps` | discovery.rs:35 | `secureCaps` |
| `fn point_caps` | discovery.rs:39 | `pointCaps` |
| `fn sampled_floor_usdc` (limb loops unrolled: lines 56-68, 69-74, 79-84) | discovery.rs:48 | `sampledFloorUsdc` with `Discovery.mulWide`, `Discovery.scaleE6`, `Discovery.divLimbs` |
| `type Support` | discovery.rs:91 | `Support` |
| `const POINT` | discovery.rs:93 | `POINT` |
| `fn span` | discovery.rs:94 | `span` |
| `fn meet` | discovery.rs:100 | `meet` |
| `fn overlap` (the line-124 predicate is factored as a function) | discovery.rs:109 | `overlap`, `Discovery.tooShort` |
| `fn depth_multiple_bps` | discovery.rs:132 | `depthMultipleBps` |
| `fn depth_budget` | discovery.rs:141 | `depthBudget` |
| `fn floor_cap` | discovery.rs:146 | `floorCap` |
| `const MAX_POSITION_NOTIONAL` (private) | discovery.rs:164 | `MAX_POSITION_NOTIONAL` |
| `fn closeout_notional_cap` | discovery.rs:167 | `closeoutNotionalCap` |
| `fn validate_live_notional` | discovery.rs:182 | `validateLiveNotional` |

39 items, 39 modelled, none skipped. Test-only code: `tests/margin.rs`, `tests/solvency.rs`, `tests/discovery.rs` (vectors reproduced as `decide` checks) and `tests/kani_{margin,solvency,discovery}.rs` (`#[cfg(kani)]`, settled below), not modelled.

## Functions, theorems, Kani harnesses

| Rust function | Lean specification | Theorems | Status | Kani harness settled |
|---|---|---|---|---|
| `margin_requirement_ceil` margin.rs:28 | `marginRequirementCeil` | `marginRequirementCeil_eq` (exact ceiling or `Overflow`, full `u64 × u16`), `marginRequirementCeil_ceiling`, `marginRequirementCeil_overflow_iff`, `marginRequirementCeil_mono` (both arguments), `marginRequirementCeil_ok_of_rate_le` | proven | `margin_requirement_is_ceiling_500`, `margin_requirement_is_ceiling_200`, `margin_requirement_monotone_notional`, `margin_requirement_boundaries` (vectors) |
| `initial_margin_requirement` margin.rs:19 | `initialMarginRequirement` | `initialMarginRequirement_eq` | proven | (same harnesses) |
| `validate_requested_initial_margin` margin.rs:37 | `validateRequestedInitialMargin` | `validateRequestedInitialMargin_ok_iff`, `validateRequestedInitialMargin_error` | proven | `margin_requested_current_policy` |
| `margin_pair_admissible` margin.rs:46 | `marginPairAdmissible` | `marginPairAdmissible_iff` | proven | `baseline_margin_pair_preserved`, `tier1_requires_strict_oracle_bounds_and_template`, `invalid_margin_pairs_fail_closed` |
| `is_margin_pair_admissible` margin.rs:63 | `isMarginPairAdmissible` | `isMarginPairAdmissible_iff` (the two-row table, every input), `isMarginPairAdmissible_iff_marginPairAdmissible` | proven | same three |
| `free_user_atoms_total` solvency.rs:25 | `LedgerView.freeUserAtomsTotal` | `freeUserAtomsTotal_eq`, `freeUserAtomsTotal_ok_iff` (free + seed + allocated + backing + claims = recognized ≤ vault), `freeUserAtomsTotal_le_vault`, `freeUserAtomsTotal_error_iff` (fails exactly on inconsistent ledgers), `freeUserAtomsTotal_invalid_iff`, `freeUserAtomsTotal_overflow_iff`, `freeUserAtomsTotal_donation`, `freeUserAtomsTotal_antitone` | proven | `ledger_partition_equals_recognized_atoms`, `vault_donation_does_not_create_free_claims`, `ledger_rejects_underbacked_or_overflowed_partition` |
| `live_point_cap`, `live_point_market_cap` discovery.rs:20-25 | `livePointCap`, `livePointMarketCap` | `livePointCap_eq`, `livePointMarketCap_eq`, `livePointCaps_mono` | proven | part of `point_caps_monotone_and_ordered` |
| `sampled_caps`, `secure_caps`, `point_caps` discovery.rs:28-45 | `sampledCaps`, `secureCaps`, `pointCaps` | `sampledCaps_eq`, `sampledCaps_saturated`, `pointCaps_mono_ordered` (every floor, both modes) | proven | `point_caps_monotone_and_ordered` |
| `sampled_floor_usdc` discovery.rs:48 | `sampledFloorUsdc` | `Discovery.mulWide_spec`, `Discovery.scaleE6_spec`, `Discovery.divLimbs_spec`, `sampledFloorUsdc_eq` (exact `⌊F·P·10^6/(10^d·2^64)⌋`, every `u128` floor and price), `sampledFloorUsdc_rounds_down`, `sampledFloorUsdc_mono`, `sampledFloorUsdc_price100_d9` | proven | `sampled_floor_conversion_rounds_down` |
| `span` discovery.rs:94 | `span` | `span_ok_iff`, `span_error_iff` | proven | — |
| `meet` discovery.rs:100 | `meet` | `meet_comm`, `meet_assoc`, `meet_idem`, `meet_none`, `meet_le`, `meet_point` | proven | — |
| `overlap` discovery.rs:109 | `overlap` | `overlap_ok_cases`, `overlap_inside` (window inside every priced leg), `overlap_sampled_window` (≥ 120 s with a non-lone sampled leg), `overlap_two_same_legs` | proven | `sampled_support_requires_120s_common_overlap` |
| `depth_multiple_bps`, `depth_budget` discovery.rs:132-143 | `depthMultipleBps`, `depthBudget` | `depthMultipleBps_spec`, `depthBudget_le_cap`, `depthBudget_error_iff`, `depthBudget_mono` (depth and multiple), `depthBudget_full`, `depthBudget_single` | proven | `depth_budget_bounded_by_policy_cap`, `depth_budget_single_row_no_greater_than_multirow` |
| `floor_cap` discovery.rs:146 | `floorCap` | `floorCap_eq`, `floorCap_ok`, `floorCap_errors`, `floorCap_mono`, `floorCap_kani_families` | proven | `robust_cap_tightens_with_deviation_and_safety`, `zero_floor_or_zero_cap_parameters_rejected` |
| `closeout_notional_cap` discovery.rs:167 | `closeoutNotionalCap` | `closeoutNotionalCap_eq` | proven | — |
| `validate_live_notional` discovery.rs:182 | `validateLiveNotional` | `validateLiveNotional_eq`, `validateLiveNotional_ok_iff` (accepts exactly the notionals under every cap) | proven | `live_notional_rejects_above_any_cap` |

Kani harnesses settled at full width: 19 of 19 (8 margin, 3 solvency, 8 discovery).

## Open

Nothing stated in the mission is left unproven. Not attempted: a closed form of `overlap` for arbitrary lists beyond `overlap_ok_cases`, `overlap_inside` and `overlap_sampled_window`.

## Axioms

`#print axioms` for every theorem: only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or a subset; `livePointCap_eq`, `livePointMarketCap_eq`, `initialMarginRequirement_eq`, `validateRequestedInitialMargin_error` use none. No `bv_decide`, no `native_decide`. `grind` is used for four ring identities (`mulWide_spec`, `divChain`, `divLimbs_spec`, `sampledFloorUsdc_price100_d9`) and adds no axiom.

## Differences between the Rust and the Kani statements

- Kani proved the margin ceiling for `u16` notionals (and a 24/32-bit ladder) and monotonicity for `u16` notionals at rate 500; the Lean theorems cover every `u64` notional and every `u16` rate, and monotonicity in the rate too.
- `sampled_support_requires_120s_common_overlap` draws the window start from `u16`. At full `u32` width the statement needs one extra hypothesis: the window must not be `(u32::MAX, u32::MAX)`, which is the `POINT` tag; with that window the Rust returns `Ok(POINT)` (`overlap_two_same_legs`).
- `depth_budget_bounded_by_policy_cap` and `depth_budget_single_row_no_greater_than_multirow` draw the depth from `u32`, which never reaches `DEPTH_BUDGET_CAP` (`5·10^10 > 2^32`): the cap never binds there. `depthBudget_le_cap` and `depthBudget_full` cover the capped range.
- `sampled_floor_conversion_rounds_down` checks one price and nine decimals for a `u16` floor; `sampledFloorUsdc_eq` gives the result for every `u128` floor and price and every decimal count, so every path through the 256-bit product and division.
- The earlier Mathlib draft did not state margin, solvency or discovery properties; nothing was reused from it for this scope.
