# Scope X: the differential check at 54/54, one specification per Rust function

Files: `ColadaEngine/Diff/Wire.lean`, `ColadaEngine/Proofs/KaniSrc.lean`, `docs/DIFF.md`.
Rust: `colada-engine` commit 5a45cbd.

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| `compose_confidence_bps` (math.rs:221) | `Compose.composeConfidenceBps` (Spec/Compose.lean) | `KaniSrc.composeConfidenceBps_checks` (new), `_eq`, `_rounds_up`, `_le_bps`, `_wide_band`, `_inverted`, `_symmetric` (now about `Compose.*`) | proven; diff 20,000/20,000 | `confidence_rounding_matches_symmetric_breaker_band_k{1,2,32}` |
| `compose_dispersion_bps` (math.rs:240) | `Compose.composeDispersionBps` (Spec/Compose.lean) | `KaniSrc.composeDispersionBps_checks` (new), `_eq`, `_ge_max`, `_mono`, `_ok_le4000`, `composed_dispersion_nondecreasing` (now about `Compose.*`) | proven; diff 20,000/20,000 | `composed_dispersion_nondecreasing_{left,right}_fixed{0,1,4000}` |
| `AuthenticatedQuoteCap::from_authenticated_parent` (math.rs:267) | `Identity.AuthenticatedQuoteCap.fromAuthenticatedParent` | none (identity wrapper) | diff 20,000/20,000 | none |
| `identity_price_bounds_by_address_equality` (math.rs:460) | `Identity.identityPriceBoundsByAddressEquality` | none in this scope | diff 20,000/20,000 (all 3 error variants + ok) | none |

Differential check (`scripts/diff-vectors.sh --count 20000`, then `scripts/diff-check.sh`):
`functions=54/54 rows=1080000 mismatches=0 not_wired=none`; 56/56 Rust error variants hit.

Duplicates removed: `KaniSrc.composeDispersionBps` and `KaniSrc.composeConfidenceBps`. Before
deleting them, each was proven equal to its `Compose.*` counterpart for every input (no
precondition); the two `_checks` theorems keep that statement in the form the closed-form proofs
use. Theorem names are unchanged, so `docs/KANI.md` needed no rename.

## Open

None.

## Axioms (`#print axioms`, every theorem of Proofs/KaniSrc.lean)

| theorem | axioms |
|---|---|
| `composeDispersionBps_checks` | [propext, Classical.choice, Quot.sound]  |
| `composeConfidenceBps_checks` | [propext, Classical.choice, Quot.sound]  |
| `bps_val` | none  |
| `composeDispersionBps_eq` | [propext, Classical.choice, Quot.sound]  |
| `composeDispersionBps_ge_max` | [propext, Classical.choice, Quot.sound]  |
| `composeDispersionBps_mono` | [propext, Classical.choice, Quot.sound]  |
| `composeDispersionBps_ok_le4000` | [propext, Classical.choice, Quot.sound]  |
| `composed_dispersion_nondecreasing` | [propext, Classical.choice, Quot.sound]  |
| `composeConfidenceBps_eq` | [propext, Classical.choice, Quot.sound]  |
| `composeConfidenceBps_rounds_up` | [propext, Classical.choice, Quot.sound]  |
| `composeConfidenceBps_le_bps` | [propext, Classical.choice, Quot.sound]  |
| `composeConfidenceBps_wide_band` | [propext, Classical.choice, Quot.sound]  |
| `composeConfidenceBps_inverted` | [propext, Classical.choice, Quot.sound]  |
| `composeConfidenceBps_symmetric` | [propext, Classical.choice, Quot.sound]  |
| `breaker_symmetric` | [propext, Quot.sound]  |
| `checkedFill_buy_eq` | [propext]  |
| `checkedFill_sell_eq` | [propext]  |
| `ok_of_ite2` | none  |
| `ite_max_le` | [propext, Classical.choice, Quot.sound]  |
| `le_ite_min` | [propext, Classical.choice, Quot.sound]  |
| `checkedFill_buy_least` | [propext, Classical.choice, Quot.sound]  |
| `checkedFill_sell_greatest` | [propext, Classical.choice, Quot.sound]  |
| `checkedFill_sell_ok` | [propext, Quot.sound]  |
| `checkedFill_buy_ok` | [propext, Classical.choice, Quot.sound]  |
| `secure_fill_buy_bounds` | [propext, Classical.choice, Quot.sound]  |
| `secure_fill_sell_bounds` | [propext, Classical.choice, Quot.sound]  |
| `checkedPriceBounds_errors` | [propext, Quot.sound]  |
| `openPreHaircutRequirement_invalid_decimals` | [propext, Classical.choice, Quot.sound]  |
| `fundedNet_outOfEnvelope` | none  |
| `referenceStepAt_unfold` | none  |
| `stepDelta_zero` | [propext, Quot.sound]  |
| `referenceStep_zero_elapsed` | [propext, Classical.choice, Quot.sound]  |
| `referenceStep_moves_exactly` | [propext, Quot.sound]  |
| `funding_long_idle_pnl_bounded` | [propext, Classical.choice, Quot.sound]  |

No `sorry`, no `native_decide`, no `bv_decide`, no extra axiom.

## Differences found between the Rust and the earlier draft or the Kani statements

- The two deleted copies and `Spec/Compose.lean` agree on every input (proven), so neither
  misread the Rust. The copies wrote the `u16` bound as `b ≤ 65535` and the `u64` checks as
  `U64_MAX < v`; `Compose` writes `v < 2^16` and `v < 2^64`: same sets.
- Both `checked_sub` exits of `compose_confidence_bps` (`U256Underflow`) are dead: the
  `InvertedPriceBounds` check before them already refuses `lower > point` and `point > upper`
  (`composeConfidenceBps_checks`, `composeConfidenceBps_eq`).
- All four `U256Overflow` exits of `compose_dispersion_bps` are dead for `u16` inputs
  (`composeDispersionBps_eq`).
- `docs/scope/s.md` (not owned by this scope) still names `KaniSrc.composeDispersionBps` and
  `KaniSrc.composeConfidenceBps` as the specifications; they are now `Compose.*`.
