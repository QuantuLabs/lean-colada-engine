# Scope T: the remaining items of `math.rs`

Rust: `colada-engine/src/math.rs` at commit 5a45cbd. Lean specifications:
`ColadaEngine/Spec/Compose.lean`, `ColadaEngine/Spec/Identity.lean`. Proofs:
`ColadaEngine/Proofs/Compose.lean`, `ColadaEngine/Proofs/Identity.lean`.

Method: every item of `math.rs` outside `#[cfg(test)]` (lines 1–638) was listed with
`grep -nE "fn |const |struct |enum |type |impl "` and checked against the `math.rs:<line>`
citations of `ColadaEngine/**/*.lean`. 68 items; 54 already had a Lean counterpart; the 14
below did not and are covered here (plus the derived `PartialEq` of `U256` and the derived
`Default` of `SecureReferenceVNext`). No item of `math.rs` is now without a counterpart.

The specifications are checked against the 20 Rust rows of each
`diff/sample/math.<function>.jsonl` (`compose_confidence_bps`, `compose_dispersion_bps`,
`identity_price_bounds_by_address_equality`, `AuthenticatedQuoteCap.from_authenticated_parent`):
80 `example`s, each closed by `rfl` (the kernel evaluates the specification).

| Rust item (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `compose_confidence_bps` (math.rs:221) | `Compose.composeConfidenceBps` | `composeConfidenceBps_eq` (closed form), `_ok_iff`, `_inverted_iff`, `_narrowing_iff`, `_envelope_iff`, `_error_cases`, `_covers`, `_least`, `_zero_iff`, `_le_bps_iff`, `_mono`; non-monotonicity in `point` shown by an `example` | proven | `confidence_rounding_matches_symmetric_breaker_band_*` (k ≤ 32 there; every `u128` band here) |
| `compose_confidence_bps` with `secure_breaker_allows_open` (math.rs:221, 629) | — | `breaker_iff_confidence`, `breaker_refuses_far` | proven | the breaker half of `confidence_rounding_matches_symmetric_breaker_band_*`, every reference and price |
| `compose_dispersion_bps` (math.rs:240) | `Compose.composeDispersionBps` | `composeDispersionBps_eq` (closed form), `_error_iff`, `_comm`, `_zero_left`, `_ge`, `_product`, `_chain`, `_chain_down`, `_mono` | proven | `composed_dispersion_nondecreasing_*` (6 instances, `a ≤ b ≤ 4000`, fixed ∈ {0, 1, 4000} there; every `u16` pair here) |
| `AuthenticatedQuoteCap` (math.rs:264) | `Identity.AuthenticatedQuoteCap` | — (a wrapper) | defined | – |
| `AuthenticatedQuoteCap::from_authenticated_parent` (math.rs:267) | `Identity.AuthenticatedQuoteCap.fromAuthenticatedParent` | `capQuoteWideAuth_eq_min` (with `cap_quote_wide`, math.rs:376) | proven | cap half of `authenticated_cap_and_u256_narrowing_full_limbs` |
| `identity_price_bounds_by_address_equality` (math.rs:460) | `Identity.identityPriceBoundsByAddressEquality` (mints as `Vector UInt8 32`) | `isDefault_iff`, `identity_eq`, `identity_ok_iff`, `identity_default_iff`, `identity_mismatch_iff`, `identity_decimals_iff`, `identity_bounds_checked`, `identity_quote_value`, `identity_atoms`, `identity_u64_fits`, `identity_credit`, `identity_impairment` | proven | `identity_quote_exact`, `identity_inverse_exact_payout`, `identity_inverse_exact_debit` (amount ≤ 10000 there), `kani1_wide_identity_quote_exact_u64` and `kani1_wide_identity_inverse_exact_u64` (KILLED-TIMEOUT in FORMAL-KANI2/3): every `u64` here, through the identity function's own output |
| `U256::ZERO`, `ONE`, `MAX` (math.rs:35–37) | `Identity.U256_ZERO`, `U256_ONE`, `U256_MAX'`, `limbsMax` | `u256_constants`, `u256_max_top` | proven | – |
| `#[derive(PartialEq, Eq)]` of `U256` (math.rs:31) | `Limbs.U256` `deriving DecidableEq` | `u256_eq_iff` | proven | – |
| type aliases `CollateralAtoms`, `QuoteE6`, `QuoteE6Wide`, `SignedQuoteE6`, `PriceQ64` (math.rs:5–9) | `Identity.CollateralAtoms` … `PriceQ64`, ranges `InU64`, `InU256`, `InI128`, `InU128` | — (declarations) | defined | – |
| `SECURE_IM_FLOOR_BPS` (math.rs:526) | `Identity.SECURE_IM_FLOOR_BPS` | — (constant; not read by any function of the crate) | defined | – |
| `#[derive(Default)]` of `SecureReferenceVNext` (math.rs:538) | `Identity.secureReferenceDefault` | — (constant) | defined | – |

Already covered elsewhere, checked: `Q64_ONE`, `QUOTE_E6_SCALE`, `BPS_DENOMINATOR`,
`COLLATERAL_FACTOR_BPS` (math.rs:11–14) and `SECURE_ONE_Q32` (math.rs:528) are
`Spec/Basic.lean`'s `Q64`, `E6`, `BPS`, `CF_BPS`, `Q32`; `MathError` (math.rs:17) is
`Spec/Basic.lean`; the derived equality of `MathError`, `PriceBoundsQ64`, `OpenRequirement`,
`FinalDebitPartition`, `SecureStepMode`, `SecureReferenceVNext` is Lean's derived
`DecidableEq` on the same fields.

## What the theorems say, in money terms

- `compose_confidence_bps` returns the **least** whole number of bps `b` such that
  `point · (1 ± b/10000)` contains `[lower, upper]` (`_covers` + `_least`): never narrower than
  the band (nobody relying on it sees a price outside), never a whole bps wider. It is 0 only
  for a degenerate band, at most 100 % exactly when `upper ≤ 2·point`, it can only grow when
  the band widens around the same point, and it is **not** monotone in `point` (example
  `[100, 200]`: 10000, 3334, 5000 bps at points 100, 150, 200).
- The open breaker of the secure reference allows an open **exactly** when the confidence of
  the band `reference ± |price − reference|` is at most 500 bps (`breaker_iff_confidence`).
- `compose_dispersion_bps` returns `l + r + ⌈l·r/10000⌉`, the least whole bps factor at least
  `(1 + l)(1 + r)` (`_product`). Stacked up or down through two hops, a price never leaves the
  composed band (`_chain`, `_chain_down`). Symmetric, 0 is neutral, monotone, at least `l + r`.
- The identity band is granted only to one real (non-zero) address used as both collateral and
  quote, with 6 decimals; it is then `p_lo = p_hi = 2^64`, and every conversion of
  `Spec/Convert.lean` is exact at it: value, debit and payout move exactly the amount, the
  credit is exactly half, the sub-atom impairment bound is exactly 1 quote unit.

## Open

Nothing left open in this scope.

## Axioms

`#print axioms` of every theorem (scratch files under the lane `tmp/`):

- `[propext, Classical.choice, Quot.sound]`: `composeConfidenceBps_eq`, `_ok_iff`,
  `_inverted_iff`, `_narrowing_iff`, `_envelope_iff`, `_error_cases`, `_covers`, `_least`,
  `_zero_iff`, `_le_bps_iff`, `_mono`, `composeDispersionBps_error_iff`, `_product`, `_chain`,
  `breaker_iff_confidence`, `isDefault_iff`, `identity_eq`, `identity_ok_iff`,
  `identity_default_iff`, `identity_mismatch_iff`, `identity_decimals_iff`,
  `identity_bounds_checked`, `identity_quote_value`, `identity_atoms`, `identity_credit`,
  `identity_impairment`.
- `[propext, Quot.sound]`: `composeDispersionBps_eq`, `_zero_left`, `_ge`, `_chain_down`,
  `_mono`, `breaker_refuses_far`, `capQuoteWideAuth_eq_min`, `u256_max_top`, `u256_eq_iff`.
- none: `composeDispersionBps_comm`, `identity_u64_fits`, `u256_constants`.

No `bv_decide`, `native_decide`, `sorry` or added axiom.

## Differences found between the Rust and the earlier draft or the Kani statements

- The earlier draft (`formal-aristotle2/lemmas/Colada.lean`) has no statement about
  `compose_confidence_bps`, `compose_dispersion_bps`, the identity band or the authenticated
  cap: everything here is new.
- `compose_confidence_bps` refuses a zero `point` with `InvertedPriceBounds`, not `ZeroPrice`
  (the Kani harness asserts the same; recorded so nobody "fixes" the specification).
- `compose_confidence_bps` reports a too-wide band with two different errors: `OutOfEnvelope`
  for a width in `[2^16, 2^64)` bps, `InvalidNarrowing` from `2^64` bps (reached when `point`
  is tiny against `upper`: sample row `point = 3418, lower = 3417, upper =
  6305097124393928161` gives `InvalidNarrowing`, row `1423, 1423, 10749` gives
  `OutOfEnvelope`). Proven exactly
  (`_envelope_iff`, `_narrowing_iff`).
- The `U256Overflow` exits of `compose_dispersion_bps` are unreachable for `u16` inputs
  (`composeDispersionBps_error_iff`); the Kani harness only asserts `unwrap` for `≤ 4000`.
- The identity band carries no decimals: the conversions are exact at it only at 6 decimals,
  the value the function checks on the authenticated mint. A caller that passed other
  collateral decimals to the conversions with this band would misprice by `10^(d−6)`; since the
  two mints are the same address this requires reading the decimals from somewhere else.
  `identity_price_bounds_by_address_equality` is not called by any non-test code of the crate.
- `Spec/Secure.lean` cites `math.rs:518`–`536` and `545`, `554`, `582`, `612`, `625`, `629`
  for items that are at `math.rs:521`–`539`, `546`, `556`, `589`, `613`, `629`, `633` at
  commit 5a45cbd (offsets of 1 to 7 lines; e.g. its `math.rs:629` names
  `secure_breaker_allows_open_sides`, which is at `math.rs:633`, line 629 being
  `secure_breaker_allows_open`). The definitions match the Rust; only the citations drift.
