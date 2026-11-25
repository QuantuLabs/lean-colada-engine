# Scope S: the Kani harnesses of `src/`

Files: `ColadaEngine/Proofs/KaniSrc.lean`, `docs/KANI.md` (one row per harness, 133 rows).
Rust: `colada-engine` commit 5a45cbd.

| Rust function (file:line) | Lean specification | theorems (Proofs/KaniSrc.lean) | status | Kani harness it settles |
|---|---|---|---|---|
| `compose_dispersion_bps` (math.rs:240) | `KaniSrc.composeDispersionBps` (new) | `composeDispersionBps_eq`, `_ge_max`, `_mono`, `_ok_le4000`, `composed_dispersion_nondecreasing` | proven | `composed_dispersion_nondecreasing_{left,right}_fixed{0,1,4000}` (6) |
| `compose_confidence_bps` (math.rs:221) | `KaniSrc.composeConfidenceBps` (new) | `composeConfidenceBps_eq`, `_rounds_up`, `_le_bps`, `_wide_band`, `_inverted`, `_symmetric` | proven | `confidence_rounding_matches_symmetric_breaker_band_k{1,2,32}` (3) |
| `secure_breaker_allows_open` (math.rs:625) | `Secure.breakerAllowsOpen` | `breaker_symmetric` | proven | same 3 |
| `checked_secure_fill` (math.rs:612), `secure_fill` (math.rs:582) | `Secure.checkedFill`, `Secure.fill` | `checkedFill_buy_eq`, `checkedFill_sell_eq`, `checkedFill_buy_least`, `checkedFill_sell_greatest`, `checkedFill_buy_ok`, `checkedFill_sell_ok`, `secure_fill_buy_bounds`, `secure_fill_sell_bounds` | proven | `secure_fill_checked_directional_rounding_bounds_*` (16) |
| `secure_reference_step_at` (math.rs:554) | `Secure.referenceStepAt` | `stepDelta`, `referenceStepAt_unfold`, `stepDelta_zero`, `referenceStep_zero_elapsed`, `referenceStep_moves_exactly` | proven | `secure_reference_frozen_and_zero_elapsed`, `secure_reference_nonzero_elapsed_rate_and_step_cap_*` (11) |
| `checked_price_bounds` (math.rs:297) | `checkedPriceBounds` | `checkedPriceBounds_errors` | proven | `conversion_validation_precedence` |
| `open_pre_haircut_requirement` (math.rs:387) | `openPreHaircutRequirement` | `openPreHaircutRequirement_invalid_decimals` | proven | `open_allocation_availability_and_narrowing_precedence*` (6) |
| `funded_net_and_capped` (math.rs:490) | `Funding.fundedNet` | `fundedNet_outOfEnvelope` | proven | `funded_mixed_price_and_half_index_signed_floor` |
| `funding_index_step_q64_64` + `funding_pnl_for_signed_size_values` (funding.rs) | `Funding.indexStep`, `Funding.fundingPnl` | `funding_long_idle_pnl_bounded` | proven | `funding_long_idle_pnl_bounded` |

Every other harness is settled by a theorem of another module; `docs/KANI.md` names it for each row.

## Open

Nothing. All 133 harnesses and the 22 widened harnesses Kani could not finish are mapped to a
theorem that holds for every value. Limits of that mapping:

- 12 of the 22 widened harnesses (`prog`) compile the program crate's copy of the arithmetic; the
  Lean specifications mirror the engine. They are settled for the engine functions only; equality of
  the two copies is not checked here.
- For harnesses over fixed instances (`k`, `d`, prices like `k·2^64/4`), the theorem is a closed form
  for every value; reading the harness's numbers off it is a substitution, not restated per instance.

## Axioms

`#print axioms` on every theorem of `Proofs/KaniSrc.lean` (scratch file under the lane TMPDIR):
only `propext`, `Quot.sound`, `Classical.choice` (standard Lean); `composeConfidenceBps_inverted`,
`fundedNet_outOfEnvelope`, `referenceStepAt_unfold` use none. No `bv_decide`, no `native_decide`,
no `sorry`, no `axiom`.

| theorem | axioms |
|---|---|
| `composeDispersionBps_eq` | propext, Quot.sound |
| `composeDispersionBps_ge_max` | propext, Quot.sound |
| `composeDispersionBps_mono` | propext, Quot.sound |
| `composeDispersionBps_ok_le4000` | propext, Quot.sound |
| `composed_dispersion_nondecreasing` | propext, Quot.sound |
| `composeConfidenceBps_eq` | propext, Quot.sound |
| `composeConfidenceBps_rounds_up` | propext, Classical.choice, Quot.sound |
| `composeConfidenceBps_le_bps` | propext, Classical.choice, Quot.sound |
| `composeConfidenceBps_wide_band` | propext, Classical.choice, Quot.sound |
| `composeConfidenceBps_inverted` | none |
| `composeConfidenceBps_symmetric` | propext, Classical.choice, Quot.sound |
| `breaker_symmetric` | propext, Quot.sound |
| `checkedFill_buy_eq` | propext |
| `checkedFill_sell_eq` | propext |
| `checkedFill_buy_least` | propext, Classical.choice, Quot.sound |
| `checkedFill_sell_greatest` | propext, Classical.choice, Quot.sound |
| `checkedFill_sell_ok` | propext, Quot.sound |
| `checkedFill_buy_ok` | propext, Classical.choice, Quot.sound |
| `secure_fill_buy_bounds` | propext, Classical.choice, Quot.sound |
| `secure_fill_sell_bounds` | propext, Classical.choice, Quot.sound |
| `checkedPriceBounds_errors` | propext, Quot.sound |
| `openPreHaircutRequirement_invalid_decimals` | propext, Classical.choice, Quot.sound |
| `fundedNet_outOfEnvelope` | none |
| `referenceStepAt_unfold` | none |
| `stepDelta_zero` | propext, Quot.sound |
| `referenceStep_zero_elapsed` | propext, Classical.choice, Quot.sound |
| `referenceStep_moves_exactly` | propext, Quot.sound |
| `funding_long_idle_pnl_bounded` | propext, Classical.choice, Quot.sound |

## Differences found between the Rust and the earlier draft or the Kani statements

- `compose_confidence_bps` has two refusals for a too-wide band, chosen by size: a confidence of 65536
  up to `2^64 − 1` bps is `OutOfEnvelope`, one of `2^64` bps or more (deviation ≥ `2^64·point/10000`, e.g.
  `point = 1`, `upper = 2^61`) is `InvalidNarrowing` from `try_u64`. The harness only checks the first
  (an 8× band). Callers that match on `OutOfEnvelope` alone miss the second.
- `funding_index_carry_reconstructs_numerator_*` asserts `|carry| < 9000` for an incoming carry of any
  `i16`; `Funding.indexStep_invariant` assumes `|carry| < 9000` on entry. The harness's form follows
  from `indexStep_closed` + `tdiv_facts` with no such hypothesis.
- `secure_fill_..._buy`: the bound `fill ≥ x` holds for every `x`, including 0 (the harness assumes
  `x ≥ 1`); only `p ≥ 1` is needed.
- `funding_long_idle_pnl_bounded` holds for every `i64` size and premium, not only `i16`/`i32`.
- Lane C listed `checkedFill_buy`/`checkedFill_sell` as open (stuck peeling the narrowing `if`);
  `secure_fill_buy_bounds`/`secure_fill_sell_bounds` prove stronger forms (least/greatest fill).
- `Spec/Convert.lean`'s header says the unreachability of `div_rem_bounded`'s overflow exit is "not
  proved here"; `Proofs/U256.lean` (`divRemBounded_refines`) proves it.
