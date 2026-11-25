# Scope SA: the written contract (`spec.md`), clause by clause

Source: `colada-engine/spec.md` at engine commit 5a45cbd. The full clause-by-clause map (119
clauses) is `docs/SPEC_MAP_SA.md`. This file lists the theorems written for the rows that had no
theorem stating them exactly (`ColadaEngine/Proofs/SpecMapSA.lean`,
`ColadaEngine/Proofs/SpecMapSA2.lean`, namespace `ColadaEngine.SpecMapSA`).

Totals of the map: 65 clauses proven by earlier theorems, 12 proven by the theorems below,
18 proven under a stated hypothesis (4 of them by the theorems below), 0 with only a weaker
theorem, 0 without a theorem, 18 descriptive, 6 marked `differs: see lane result`.

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `clamp_funding_premium_q32` (funding.rs:26) | `Funding.clampPremium` | `clampPremium_eq` (clause Funding.4) | proven (premium is `i64`) | premium half of `funding_rate_deadband_and_cap` |
| `div_i128_floor` (funding.rs:141) | `Funding.divFloor` | `divFloor_is_floor`, `divFloor_ok_iff`, `div_refusals` (Funding.15) | proven, both divisor signs, every `i128` pair | – |
| `div_i128_trunc_toward_zero` (funding.rs:39) | `Funding.divTrunc` | `divTrunc_is_trunc`, `div_refusals` (Funding.15) | proven | – |
| `funding_pnl_for_signed_size_values` (funding.rs:105) | `Funding.fundingPnl` | `fundingPnl_zero_size` (Funding.11), `fundingPnl_direction` (Funding.13) | proven (carry is `u64`) | sign half of `funding_pnl_floor_remainder_canonical` |
| `price_pnl_for_quote_notional` (funding.rs:156) | `Funding.pricePnl` | `pricePnl_zero_args` (Funding.16) | proven | zero-argument half of `price_pnl_one_directional_rounding` |
| `secure_reference_step_at` (math.rs:556) | `Secure.referenceStepAt`, `Secure.stepNum` | `stepNum_eq_documented` (Reference.3, Reference.4) | proven, every input | elapsed-time part of `secure_reference_nonzero_elapsed_rate_and_step_cap_*` |
| `secure_reference_step` (math.rs:545) | `Secure.referenceStep` | `referenceStep_move_bounds` (Reference.5) | proven (`ref_q32 <= SECURE_P_MAX_Q32`) | `secure_reference_nonzero_elapsed_rate_and_step_cap_*` (every elapsed time and reference, not the sampled fractions) |
| constants (math.rs:518-526) | `Secure.*`, `Identity.SECURE_IM_FLOOR_BPS` | `secure_constants` (Reference.1, definitional) | proven | – |
| `credited_quote_e6_wide` (math.rs:364), `displayed_subatom_impairment_bound_quote_e6` (math.rs:450), `final_debit_partition` (math.rs:412) | `creditedQuoteE6Wide`, `displayedSubatomImpairmentBoundQuoteE6`, `finalDebitPartition` | `invalidDecimals_rest` (Units.11), `creditedQuoteE6Wide_zero_price` (Units.12) | proven | – |
| `final_debit_partition` (math.rs:412) | `finalDebitPartition` | `finalDebitPartition_short_covered` (Collateral.14) | proven (`loss`, `eligible` `u64`, `p_lo` `u128`) | short-cover case of `final_debit_partition_exact_cover_and_wide_clamp_*` |
| `compose_confidence_bps` (math.rs:221) | `Compose.composeConfidenceBps` | `composeConfidenceBps_zero` (Arithmetic.12, Units.12) | proven | – |
| `secure_caps`, `point_caps` (discovery.rs:35, :39) | `secureCaps`, `pointCaps` | `secureCaps_pointCaps` (Discovery.4, Discovery.5, definitional) | proven | – |
| `overlap` (discovery.rs:109) | `overlap` | `overlap_all_points`, `overlap_nil` (Discovery.16), `overlap_sampled` (Discovery.17, 18), `overlap_unsampled` (Discovery.17, 19) | proven | `sampled_support_requires_120s_common_overlap` (refused side and accepted side, every leg list) |

## Open

None: every normative clause of `spec.md` has a theorem (or, for the six rows marked
`differs`, a theorem of the exact behaviour of the specification).

## Axioms

`#print axioms` for every theorem above (scratch file, Lean 4.36.0):

- `secure_constants`, `secureCaps_pointCaps`, `creditedQuoteE6Wide_zero_price`: no axioms.
- `div_refusals`, `fundingPnl_zero_size`, `pricePnl_zero_args`, `composeConfidenceBps_zero`,
  `overlap_nil`: `propext`.
- `divTrunc_is_trunc`: `propext`, `Quot.sound`.
- `clampPremium_eq`, `divFloor_is_floor`, `divFloor_ok_iff`, `fundingPnl_direction`,
  `stepNum_eq_documented`, `referenceStep_move_bounds`, `invalidDecimals_rest`,
  `finalDebitPartition_short_covered`, `overlap_all_points`, `overlap_sampled`,
  `overlap_unsampled`: `propext`, `Classical.choice`, `Quot.sound`.

No `bv_decide`, no `native_decide`, no `sorry`.

## Differences found between the Rust and the earlier draft or the Kani statements

- The earlier Mathlib draft and the Kani harnesses state `div_i128_floor` only for positive
  divisors (as does `divFloor_pos`); `divFloor_is_floor` covers negative divisors too.
- The Kani harness `secure_reference_nonzero_elapsed_rate_and_step_cap_*` samples the elapsed
  time at fixed fractions; `referenceStep_move_bounds` holds for every elapsed time, and
  `stepNum_eq_documented` shows the Rust's `i64` saturation of `unix − r.unix` never changes
  the movement budget.
- Six clauses of the written contract are marked `differs: see lane result` in
  `docs/SPEC_MAP_SA.md`; for each, the map cites the theorem of the behaviour the specification
  has.
