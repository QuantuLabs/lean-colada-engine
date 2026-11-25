# Scope J: the differential check

Scope J proves no theorem. It runs every executable specification against the Rust on the
recorded vectors (`docs/DIFF.md`), which is what makes the theorems of the other scopes about
Colada's code and not about a parallel formula.

Run: `scripts/diff-check.sh`. Result at engine commit `5a45cbd`, 20,000 vectors per function:
`functions=50/54 rows=1000000 mismatches=0`, and the same at 200,000 per function (see
"Runs" below).

## Table

"Rows" = rows checked / rows identical. "Lean" names the specification called (and `+ limbs`
when the limb mirror is run on the same row). The Kani column names the harness family whose
property the specification's theorems settle, as listed in the owning scope (a, b, c, e); the
differential check itself settles no Kani harness, it ties those theorems to the Rust.

| Rust function | Lean specification | theorems | status | rows (20k run) |
|---|---|---|---|---|
| `math.rs:39` `U256::from_u64` | `Spec.fromU64` + `Limbs.U256.fromU64` | scope a | identical | 20,000 / 20,000 |
| `math.rs:43` `U256::from_u128` | `Spec.fromU128` + `Limbs.U256.fromU128` | scope a | identical | 20,000 / 20,000 |
| `math.rs:47` `U256::from_limbs_le` | `Spec.fromLimbsLe` + `Limbs.U256.fromLimbsLe` | scope a | identical | 20,000 / 20,000 |
| `math.rs:61` `U256::checked_add` | `Spec.checkedAdd` + `Limbs.U256.checkedAdd` | scope a | identical | 20,000 / 20,000 |
| `math.rs:95` `U256::checked_mul_u64` | `Spec.checkedMulU64` + `Limbs.U256.checkedMulU64` | scope a | identical | 20,000 / 20,000 |
| `math.rs:175` `U256::div_ceil_bounded` | `Spec.divCeilBounded` + `Limbs.U256.divCeilBounded` | scope a | identical (fast-128, long and top-bit divisor paths all hit) | 20,000 / 20,000 |
| `math.rs:184` `U256::try_u64` | `Spec.tryU64` + `Limbs.U256.tryU64` | scope a | identical | 20,000 / 20,000 |
| `math.rs:192` `mul_q64_floor` | `Spec.mulQ64Floor` + `Limbs.mulQ64Floor` | scope a | identical | 20,000 / 20,000 |
| `math.rs:204` `mul_q64_ceil` | `Spec.mulQ64Ceil` + `Limbs.mulQ64Ceil` | scope a | identical | 20,000 / 20,000 |
| `math.rs:221` `compose_confidence_bps` | – | – | **not_wired** (no specification) | – |
| `math.rs:240` `compose_dispersion_bps` | – | – | **not_wired** (no specification) | – |
| `math.rs:267` `AuthenticatedQuoteCap::from_authenticated_parent` | – | – | **not_wired** (no specification) | – |
| `math.rs:297` `checked_price_bounds` | `checkedPriceBounds` | scope b | identical | 20,000 / 20,000 |
| `math.rs:310` `quote_e6_floor_wide` | `quoteE6FloorWide` | scope b | identical | 20,000 / 20,000 |
| `math.rs:346` `atoms_debit_ceil_wide` | `atomsDebitCeilWide` | scope b | identical | 20,000 / 20,000 |
| `math.rs:355` `atoms_payout_floor_wide` | `atomsPayoutFloorWide` | scope b | identical | 20,000 / 20,000 |
| `math.rs:364` `credited_quote_e6_wide` | `creditedQuoteE6Wide` | scope b | identical | 20,000 / 20,000 |
| `math.rs:376` `cap_quote_wide` | `capQuoteWide` | scope b | identical | 20,000 / 20,000 |
| `math.rs:387` `open_pre_haircut_requirement` | `openPreHaircutRequirement` | scope b | identical | 20,000 / 20,000 |
| `math.rs:412` `final_debit_partition` | `finalDebitPartition` | scope b | identical | 20,000 / 20,000 |
| `math.rs:450` `displayed_subatom_impairment_bound_quote_e6` | `displayedSubatomImpairmentBoundQuoteE6` | scope b | identical | 20,000 / 20,000 |
| `math.rs:460` `identity_price_bounds_by_address_equality` | – | – | **not_wired** (no specification) | – |
| `math.rs:490` `funded_net_and_capped` | `Funding.fundedNet` | scope c | identical | 20,000 / 20,000 |
| `math.rs:546` `secure_reference_step` | `Secure.referenceStep` | scope c | identical; 715 panic rows outside the precondition | 19,285 / 19,285 + 715 skipped |
| `math.rs:589` `secure_fill` | `Secure.fill` | scope c | identical | 20,000 / 20,000 |
| `math.rs:613` `checked_secure_fill` | `Secure.checkedFill` | scope c | identical | 20,000 / 20,000 |
| `math.rs:629` `secure_breaker_allows_open` | `Secure.breakerAllowsOpen` | scope c | identical; 954 panic rows outside the precondition | 19,046 / 19,046 + 954 skipped |
| `funding.rs:26` `clamp_funding_premium_q32` | `Funding.clampPremium` | scope c | identical | 20,000 / 20,000 |
| `funding.rs:39` `div_i128_trunc_toward_zero` | `Funding.divTrunc` | scope c | identical | 20,000 / 20,000 |
| `funding.rs:49` `funding_rate_q64_64_from_premium_q32` | `Funding.fundingRate` | scope c | identical | 20,000 / 20,000 |
| `funding.rs:59` `funding_index_step_q64_64` | `Funding.indexStep` | scope c | identical | 20,000 / 20,000 |
| `funding.rs:105` `funding_pnl_for_signed_size_values` | `Funding.fundingPnl` | scope c | identical | 20,000 / 20,000 |
| `funding.rs:141` `div_i128_floor` | `Funding.divFloor` | scope c | identical | 20,000 / 20,000 |
| `funding.rs:156` `price_pnl_for_quote_notional` | `Funding.pricePnl` | scope c | identical | 20,000 / 20,000 |
| `margin.rs:19` `initial_margin_requirement` | `initialMarginRequirement` | scope e | identical | 20,000 / 20,000 |
| `margin.rs:28` `margin_requirement_ceil` | `marginRequirementCeil` | scope e | identical | 20,000 / 20,000 |
| `margin.rs:37` `validate_requested_initial_margin` | `validateRequestedInitialMargin` | scope e | identical | 20,000 / 20,000 |
| `margin.rs:46` `margin_pair_admissible` | `marginPairAdmissible` | scope e | identical | 20,000 / 20,000 |
| `margin.rs:63` `is_margin_pair_admissible` | `isMarginPairAdmissible` | scope e | identical | 20,000 / 20,000 |
| `solvency.rs:25` `LedgerView::free_user_atoms_total` | `LedgerView.freeUserAtomsTotal` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:20` `live_point_cap` | `livePointCap` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:23` `live_point_market_cap` | `livePointMarketCap` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:28` `sampled_caps` | `sampledCaps` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:35` `secure_caps` | `secureCaps` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:39` `point_caps` | `pointCaps` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:48` `sampled_floor_usdc` | `sampledFloorUsdc` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:94` `span` | `span` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:100` `meet` | `meet` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:109` `overlap` | `overlap` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:132` `depth_multiple_bps` | `depthMultipleBps` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:141` `depth_budget` | `depthBudget` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:146` `floor_cap` | `floorCap` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:167` `closeout_notional_cap` | `closeoutNotionalCap` | scope e | identical | 20,000 / 20,000 |
| `discovery.rs:182` `validate_live_notional` | `validateLiveNotional` | scope e | identical | 20,000 / 20,000 |

Specifications at: wt/b `710cf11`, wt/c `0e9fc7a`, wt/e `87fbbf8`, main `83b167b`.

## Panic rows

The Rust panics only in the two secure functions, and only with `ref_q32 > SECURE_P_MAX_Q32`:
`secure_breaker_allows_open` at `pq.abs_diff(ref_q32) * 10_000` or `SECURE_BREAKER_BPS * ref_q32`
(954 rows, "attempt to multiply with overflow"); `secure_reference_step` at `r.ref_q32 * num`
(166 rows) or at `clamp` when `lo > hi` because `hi` is capped at `P_MAX_Q32` below `lo`
(549 rows, "min > max"). Every one of them violates the precondition `ref_q32 ≤ P_MAX_Q32`
stated on `Secure.referenceStepAt`, so every one is skipped. The precondition is sufficient,
not exact: 1,156 breaker rows and 1,236 step rows with `ref_q32 > P_MAX_Q32` do not panic, and
the specification agrees with the Rust on all of them too.

The specifications are total: on the panic rows they return a value (no `Except` case models
the panic). No theorem is stated outside the precondition.

## Runs

| vectors per function | rows | mismatches | skipped (panic) | time |
|---|---|---|---|---|
| 20,000 | 1,000,000 | 0 | 1,669 | 13 s |
| 200,000 | 10,000,000 | 0 | 16,696 | 115 s, 40 MB resident |

Mutation self-test (four mutated vector files, 50 rows each): 142 mismatches reported out of
142 mutated rows inside the precondition, exit code 1.

## Open

- `compose_confidence_bps` (`math.rs:221`), `compose_dispersion_bps` (`math.rs:240`),
  `AuthenticatedQuoteCap::from_authenticated_parent` (`math.rs:267`),
  `identity_price_bounds_by_address_equality` (`math.rs:460`): no specification exists on any
  branch; the vectors exist (20,000 each, every error variant hit) and are reported `not_wired`.

## Axioms

No theorem in this scope. `ColadaEngine/Diff/**` and `DiffCheck.lean` contain no `sorry`,
`axiom`, `partial`, `unsafe`, `implemented_by` or `native_decide` (the read loop uses `repeat`,
whose fuel-free loop lives in Lean core).

## Differences found between the Rust and the specifications

None on 1,000,000 rows (20,000 per function) nor on the 200,000-per-function run: every value
and every error variant of the 50 wired functions is identical, the limb mirrors included.
