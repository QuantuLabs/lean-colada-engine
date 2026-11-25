# Scope N: secure reference step, secure fill, open breaker

Rust: `colada-engine` at 5a45cbd, `src/math.rs` 518–633. Specification: `ColadaEngine/Spec/Secure.lean` (unchanged; lane C).
Proofs: `ColadaEngine/Proofs/Secure.lean` (lane C's step theorems kept, everything below added).
The specification was not changed: on the 20,000 `main` vectors per function the only Rust outcomes the
spec does not model are panics, and `stepPanics` / `breaker_no_overflow` characterise them.

| Rust function | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| math.rs:554 `secure_reference_step_at` / :545 `secure_reference_step` | `referenceStepAt`, `referenceStep` | `referenceStepAt_frozen`, `referenceStepAt_props` (C); `referenceStepAt_le_pmax`, `referenceStepAt_within`, `delta_rate_exact`, `delta_capped_exact`, `referenceStepAt_no_overflow`, `stepPanics_never`, `stepPanics_above`, `stepPanics_vector`, `stepChain_safe` | proven | `secure_reference_frozen_and_zero_elapsed` (frozen half), `secure_reference_nonzero_elapsed_rate_and_step_cap_*` (all 10: bound, direction, exact amount `floor(ref·ms/180,000,000)` below 30 min and `floor(ref/100)` above, for every reference and time, not only bases 100/65535) |
| math.rs:589 `secure_fill` | `fill` | `fill_buy_closed`, `fill_sell_closed`, `fill_eq_checked` (C), `checkedFill_buy_error`, `checkedFill_sell_error`, `checkedFill_buy_in_range`, `checkedFill_sell_in_range` | proven | `secure_fill_checked_directional_rounding_bounds_*` (equality half, every input) |
| math.rs:612 `checked_secure_fill` | `checkedFill` | `checkedFill_buy_closed`, `checkedFill_sell_closed`, `checkedFill_buy_ok`, `checkedFill_sell_ok`, `buyValue_bounds`, `buyValue_least`, `sellValue_bounds`, `sellValue_greatest`, `checkedFill_buy`, `checkedFill_sell`; helpers `ceilDiv_le_iff`, `le_ceilDiv_mul`, `ceilDiv_ceilDiv`, `ceilDiv_mono`, `ceilDiv_max`, `div_min`, `ite_lt_max`, `ite_lt_min`, `buy_round_once`, `sell_round_once`, `q32_pos`, `u64_q32_le_pmax`, `pmax_le_u128`, `prod_fits` | proven | `secure_fill_checked_directional_rounding_bounds_*` (all 16: direction `f ≥ x, f ≥ p, f·2^32 ≥ s, f·p·2^32 ≥ s·x` and minimality for buys, the mirror for sells; every `x, p, ref`, not 8 fixtures × x ∈ {1,7,255}) |
| math.rs:625 `secure_breaker_allows_open` / :629 `_sides` | `breakerAllowsOpen`, `breakerAllowsOpenSides` | `band_iff`, `breakerAllowsOpen_iff`, `band_mono`, `breakerAllowsOpen_mono`, `dist_between`, `breakerAllowsOpen_between`, `oneSided_core`, `breakerOneSided_iff`, `dist_le`, `breaker_no_overflow` | proven | `confidence_rounding_matches_symmetric_breaker_band_*` (breaker half: `allows ↔ 10000·dev ≤ 500·base`, for every price and reference, not only `ref = 20k·2^32`, `k ≤ 32`) |

## What the theorems say (money terms)
- Step: a step from a reference ≤ `P_MAX_Q32` with a `u64` price writes a reference ≤ `P_MAX_Q32` (`referenceStepAt_le_pmax`, and for any sequence `stepChain_safe`), moves it by at most `stepDelta` (≤ 1 %), only toward the price and never past it, keeps `lifted`, never moves slot or unix time backwards, is the identity when frozen. The amount is exactly `floor(ref·ms/180,000,000)` below 30 minutes of elapsed time and `floor(ref/100)` from 30 minutes on. `ref·num` and `ref + delta` fit in `u128`.
- Step panic: `stepPanics` is the exact condition for the Rust's `clamp` panic (`min > max`). It never holds for `ref ≤ P_MAX_Q32`; it always holds above the bound when `ref − delta > P_MAX_Q32` (except frozen and zero-move fresh steps); `stepPanics_vector` is a `main` vector that panics.
- Fill: buy price = `max(⌈s/2^32⌉, ⌈s·x/(max(p,1)·2^32)⌉)` with `s = max(p·2^32, ref)`, and sell price = `max(1, min(⌊s/2^32⌋, ⌊s·x/(max(p,1)·2^32)⌋))` with `s = min(p·2^32, ref)`. The Rust's double rounding (by `p`, then by `2^32`) gives the same result as one rounding. A buy never pays below the oracle price, the reference, the quote (for `p > 0`) or the rescaled quote, and it is the cheapest price meeting those bounds. A sell never receives above any of them except the 1-atom floor, and it is the highest such price.
- Saturation: if the checked buy fails, `secure_fill` charges `u64::MAX`. For `u64`/`u128` inputs the only failure is `InvalidNarrowing` on a buy whose true price is above `u64::MAX`, and then `secure_fill = min(true price, u64::MAX)`. A sell with a `u64` price never fails, so `secure_fill`'s sell saturation branches (1 and `u64::MAX`) and its buy 256-bit overflow branch are unreachable.
- Breaker: allowed ⟺ `0.95·ref ≤ p·2^32 ≤ 1.05·ref`, whatever the side. A price closer to the reference than an allowed one is also allowed. In one-sided mode an open that moves away from the reference against the trader is always allowed. None of its `u128` operations overflow for `ref ≤ P_MAX_Q32`.

## Open
None of the mission's properties is left open.

## Axioms
`#print axioms` for all 54 theorems (raw output: lane folder `axioms-secure-n.txt`): 4 use none (`q32_pos`, `u64_q32_le_pmax`, `pmax_le_u128`, `prod_fits`), 4 use `[propext]`, 34 use `[propext, Quot.sound]`, and 12 use `[propext, Classical.choice, Quot.sound]`. No `bv_decide`, no `native_decide`, no `sorry`.

## Differences found between the Rust and the earlier draft or the Kani statements
1. The buy harness asserts `f ≥ x`. That needs `p > 0`: with `p = 0` the Rust divides by `max(p,1) = 1` and fills a buy at `⌈ref·x/2^32⌉`. Example: `x = 5, p = 0, ref = 1` gives a fill of 1, below the quote 5. The harness assumes `p ≥ 1`. No caller exists inside this crate, so a zero oracle price must be refused by the program before `secure_fill`.
2. Dead code in `secure_fill` for its own argument types: the `checked_mul_u64` failure branch (buy and sell) and the sell narrowing fallback. `checked_secure_fill` can only return `InvalidNarrowing`, and only on buys. This matches the vectors: 2,132 buy errors and no sell errors.
3. `secure_reference_step` panics (`min > max`) for a stored reference above `P_MAX_Q32` (715 vectors), and the breaker panics on `u128` overflow for references far above it (954 vectors). Neither can happen from a reference the step has written (`stepChain_safe`), so any account that holds a reference must be created ≤ `P_MAX_Q32`.
4. In the deployed both-sides mode the breaker ignores the `buy` argument (`breakerAllowsOpen_iff`).
5. Double rounding in the fill never costs an extra atom (`buy_round_once`, `sell_round_once`). The draft L8's single-rounding formula is therefore exactly the Rust's.
