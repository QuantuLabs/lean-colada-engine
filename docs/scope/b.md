# Scope B: conversions between quote and collateral atoms, rounding, and the loss split

Rust: `colada-engine/src/math.rs` at commit 5a45cbd. Lean specifications:
`ColadaEngine/Spec/Convert.lean`, `ColadaEngine/Spec/Partition.lean`. Proofs:
`ColadaEngine/Proofs/Rounding.lean`, `ColadaEngine/Proofs/Partition.lean`.

Notation: `D = scale * 2^64`, `P = price * 10^6`. The exact quote value of `a` atoms is
`a * P / D`; the exact number of atoms worth `q` quote units is `q * D / P`. Every statement
is cleared of denominators.

**What "settles" means here.** The specifications compute in `Nat` and return the Rust's
errors at the same points. A theorem settles a Kani harness for every value **at the level
of the specification**. To carry it down to the Rust you also need (a) the `U256` limb
arithmetic to equal `Nat` arithmetic, which scope A proves, and (b) the specification to
match the Rust, which the differential test checks. All 117 applicable rows of the Rust
fixture `tests/fixtures/conversion-kernel-r2.json` already match (see the last section).

## Table

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `collateral_scale` (math.rs:287) | `collateralScale` | `Lemmas.scale_cases`, `Lemmas.scale_pos`, `scale_mono` | proven | — |
| `checked_price_bounds` (math.rs:297) | `checkedPriceBounds` | `checkedPriceBounds_ok_iff` | proven | `conversion_validation_precedence` (bounds half) |
| `quote_e6_floor_wide` (math.rs:310) | `quoteE6FloorWide` | `quoteE6FloorWide_ok`, `quoteE6FloorWide_eval` (every u64 × nonzero u128 succeeds), `quoteE6FloorWide_rounds_down`, `quoteE6FloorWide_mono_atoms`, `quoteE6FloorWide_mono_price`, `quoteE6FloorWide_antitone_decimals`, `quoteE6FloorWide_identity`, `conversions_invalid_decimals`, `conversions_zero_price` | proven | `identity_quote_exact`, `kani1_wide_identity_quote_exact_u64`, `kani1_quote_floor_exact_all_d6`, `conversion_validation_precedence` (quote part), `collateral_fractional_value_haircut_and_impairment_*` (value part) |
| `atom_ratio_wide` (math.rs:326) | `atomRatioWide` | `atomRatioWide_ok`, `atomRatioWide_eval`, `atomRatioWide_outOfEnvelope` | proven | `conversion_validation_precedence` (OutOfEnvelope part, every wide quote) |
| `atoms_debit_ceil_wide` (math.rs:346) | `atomsDebitCeilWide` | `atomsDebitCeilWide_ok`, `_eval`, `_outOfEnvelope`, `atomsDebitCeilWide_rounds_up`, `atomsDebitCeilWide_least`, `debit_sub_payout`, `atoms_mono_quote`, `atoms_antitone_price`, `atoms_mono_decimals`, `atoms_identity` | proven | `collateral_inverse_fractional_rounding_debit_*`, `identity_inverse_exact_debit_boundaries`, `kani1_debit_payout_exact_q64_k16_d6`, `kani1_wide_inverse_rounding_k3_d6`, `kani1_wide_identity_inverse_exact_u64` |
| `atoms_payout_floor_wide` (math.rs:355) | `atomsPayoutFloorWide` | `atomsPayoutFloorWide_ok`, `_eval`, `_outOfEnvelope`, `atomsPayoutFloorWide_rounds_down`, `atomsPayoutFloorWide_greatest`, `debit_sub_payout`, `atoms_mono_quote`, `atoms_antitone_price`, `atoms_mono_decimals`, `atoms_identity` | proven | `collateral_inverse_fractional_rounding_*` (payout), `identity_inverse_exact_payout`, `kani1_debit_payout_exact_q64_k16_d6`, `kani1_wide_inverse_rounding_k3_d6`, `kani1_wide_identity_inverse_exact_u64` |
| (round trips through the three conversions) | — | `round_trip_atoms`, `round_trip_quote`, `round_trip_debit_quote`, `round_trip_atoms_debit`, `round_trip_atoms_witness`, `round_trip_quote_witness` | proven | `kani1_round_trip_never_gains_atoms_k16_d6` (and the unrun `round_trip_all`) |
| `credited_quote_e6_wide` (math.rs:364) | `creditedQuoteE6Wide` | `creditedQuoteE6Wide_ok`, `_eval`, `creditedQuoteE6Wide_rounds_down`, `creditedQuoteE6Wide_ge_iff`, `creditedQuoteE6Wide_half`, `creditedQuoteE6Wide_mono_atoms`, `creditedQuoteE6Wide_mono_price` | proven | `collateral_fractional_value_haircut_and_impairment_*` (credit = value / 2, every atoms and price), the unrun `credited_all` |
| `cap_quote_wide` (math.rs:376) | `capQuoteWide` | `capQuoteWide_eq_min`, `capQuoteWide_le_value`, `capQuoteWide_le_cap` | proven | `authenticated_cap_and_u256_narrowing_full_limbs` (cap half) |
| `open_pre_haircut_requirement` (math.rs:387) | `openPreHaircutRequirement` | `openPreHaircutRequirement_ok`, `_eval` (full behaviour incl. InvalidNarrowing then InsufficientFreeAtoms), `openPreHaircutRequirement_exact`, `openPreHaircutRequirement_accepts_iff` | proven | `open_allocation_availability_and_narrowing_precedence` (its full-domain run is inconclusive in Kani), `_normal_*`, `_invalid_boundaries` |
| `final_debit_partition` (math.rs:412) | `finalDebitPartition` | `finalDebitPartition_ok`, `finalDebitPartition_conserves`, `finalDebitPartition_debit_le_eligible`, `finalDebitPartition_covered_backed`, `finalDebitPartition_uncovered_zero_iff`, `finalDebitPartition_short_covers_all_value`, `finalDebitPartition_overdebit_lt_display_bound`, `finalDebitPartition_succeeds` | proven | `kani1_final_debit_partition_backed_k16_d6`, `kani1_final_debit_partition_conserves_all`, `final_debit_partition_exact_cover_and_wide_clamp_normal_*` / `_wide_boundaries` |
| `displayed_subatom_impairment_bound_quote_e6` (math.rs:450) | `displayedSubatomImpairmentBoundQuoteE6` | `displayedSubatomImpairmentBoundQuoteE6_ok`, `_bounds`, `_eval`, `finalDebitPartition_overdebit_lt_display_bound` | proven | `collateral_fractional_value_haircut_and_impairment_*` (bound part) |

### The main results in words

- **Payout** (`atomsPayoutFloorWide_rounds_down`, `_greatest`): `b * P ≤ q * D < (b + 1) * P`. The
  user is never paid more atoms than the quote is worth, misses by less than one atom, and
  gets the largest amount that does not overpay.
- **Debit** (`atomsDebitCeilWide_rounds_up`, `_least`): `q * D ≤ c * P < q * D + P`. The protocol
  always collects at least the quote, over-collects by less than one atom, and takes the
  smallest amount that covers.
- **Valuation** (`quoteE6FloorWide_rounds_down`): `v * D ≤ a * P < (v + 1) * D`. Never over-credits.
- **Credit** (`creditedQuoteE6Wide_rounds_down`): `2 * c * D ≤ a * P < (2 * c + 2) * D`.
- **Round trips**: atoms → quote → atoms returns `b ≤ a`, with `a * P < (b + 1) * P + D`
  (loss < 1 atom + the atoms worth one quote unit); quote → atoms → quote returns `v ≤ q`, with
  `q * D < (v + 1) * D + P`; a debit is always worth at least its quote (`q ≤ v`,
  `v * D < q * D + P`); charging a user the value of their balance never takes more than the
  balance. The witnesses show both bounds are tight to within one unit (a loss of 999 where
  the bound allows at most 1000).
- **Open** (`openPreHaircutRequirement_exact`, `_accepts_iff`): the reserved allocation is
  exactly the smallest one whose credit covers the initial margin; an open is accepted exactly
  when the free atoms' credit covers the margin. Neither refusal error ever turns away a
  user who has enough.
- **Loss split**: `covered + uncovered = loss`; `debited ≤ eligible`;
  `covered * D ≤ debited * P` (the covered loss is backed); `uncovered = 0 ↔ loss * D ≤
  eligible * P ↔ theoretical ≤ eligible`; when short, every eligible atom is debited and
  `eligible * P < (covered + 1) * D` (no recoverable value left unbooked); when fully covered,
  the over-debit is worth less than the displayed sub-atom bound; and on every valid input the
  partition succeeds, so its `InvalidNarrowing` and `U256Underflow` branches are unreachable.

### Preconditions used, and where the Rust guarantees them

| Hypothesis | Where it comes from |
|---|---|
| `a ≤ U64_MAX`, `loss ≤ U64_MAX`, `eligible ≤ U64_MAX`, `im ≤ U64_MAX`, `free ≤ U64_MAX` | Rust parameter type `u64` |
| `p ≤ U128_MAX` | Rust parameter type `u128` (`PriceQ64`) |
| `collateralScale d = .ok s` | names the scale; the theorems that need valid decimals are those where the Rust has already returned `InvalidDecimals` otherwise |
| `0 < pr.pLo`, `pr.pLo ≤ pr.pHi` | `PriceBoundsQ64` has private fields; it is built only by `checked_price_bounds` (both nonzero, `p_lo ≤ p_hi`, `checkedPriceBounds_ok_iff`) or by `identity_price_bounds_by_address_equality` (both `2^64`) |
| `q * s < 2^192` (wide quote) | the exact condition under which the Rust does not return `OutOfEnvelope` (`atomRatioWide_outOfEnvelope` covers the other side) |

## Open

Nothing in the mission is left unproved. Not attempted (out of scope or weaker than what is
proved):

- The bounds on round-trip loss are proved to be strict upper bounds, plus concrete witnesses
  that come within one unit of them. A universal statement that they are attained for some
  input at every price and every decimals was not stated.
- `identity_price_bounds_by_address_equality` (math.rs:460) is not specified (it is not in
  this scope's list).

## Axioms

`#print axioms` was run on every one of the 100 declarations in the two proof files
(`lane-b/axioms.txt` in the run folder). Each depends on at most Lean's three standard axioms
`propext`, `Classical.choice`, `Quot.sound`; 15 depend on none. No `bv_decide`, no
`Lean.ofReduceBool`, no `native_decide`. Examples:

| Theorem | Axioms |
|---|---|
| `finalDebitPartition_conserves`, `finalDebitPartition_debit_le_eligible`, `finalDebitPartition_succeeds`, `openPreHaircutRequirement_eval` | propext, Quot.sound |
| `finalDebitPartition_covered_backed`, `finalDebitPartition_uncovered_zero_iff`, `finalDebitPartition_short_covers_all_value`, `finalDebitPartition_overdebit_lt_display_bound` | propext, Classical.choice, Quot.sound |
| `round_trip_atoms`, `round_trip_quote`, `round_trip_debit_quote`, `round_trip_atoms_debit` | propext, Classical.choice, Quot.sound |
| `atomsPayoutFloorWide_rounds_down`, `atomsDebitCeilWide_rounds_up`, `quoteE6FloorWide_rounds_down`, `creditedQuoteE6Wide_rounds_down` | propext, Classical.choice, Quot.sound |
| `openPreHaircutRequirement_exact`, `openPreHaircutRequirement_accepts_iff` | propext, Classical.choice, Quot.sound |
| `round_trip_atoms_witness`, `round_trip_quote_witness`, `conversions_zero_price`, `atomsDebitCeilWide_outOfEnvelope` | propext |

## Differences found between the Rust and the earlier draft or the Kani statements

1. **Line numbers.** The draft (`formal-aristotle2/lemmas/Colada.lean`) cites the program's
   `collateral_vnext/math.rs`; the public engine's lines are 22 lower (e.g. `quote_e6_floor_wide`
   is engine :310, draft :332; `final_debit_partition` engine :412, draft :434).
2. **Errors are missing from the draft.** Its `quoteFloor`, `debitCeil`, `payoutFloor`,
   `credited`, `openRequired`, `finalDebit` are total formulas. The Rust checks decimals before
   the price (`InvalidDecimals` before `ZeroPrice`), refuses a quote with
   `quote * scale ≥ 2^192` as `OutOfEnvelope` (a `U256Overflow` remapped by `map_err`), and the
   open path has `InvalidNarrowing` (atoms above `u64`) before `InsufficientFreeAtoms`.
3. **The draft's open requirement has no `free_atoms`.** Its L3 (exactness) is true and proved
   here, but it does not say when the Rust refuses. `openPreHaircutRequirement_accepts_iff`
   adds that: accepted exactly when the free atoms' credit covers the margin.
4. **The draft lets the scale be any positive number** (`hs : 0 < s`); the Rust admits exactly
   10^6, 10^7, 10^8, 10^9. The general statements stay true; the success results
   (`*_eval`, `finalDebitPartition_succeeds`) need the bound `s ≤ 10^9`.
5. **`cap_quote_wide` is not `min` in the Rust.** Below the cap it returns the low limb of the
   256-bit value (`value % 2^64`). It equals `min` only because the cap is a `u64`
   (`capQuoteWide_eq_min`). The draft wrote `min`.
6. **Division overflow is unreachable.** The draft's L10 says `div_rem_bounded` fails with
   `U256Overflow` for denominators of at least `2^255`. It never does: at the check, the
   remainder is at most `n >> 1 < 2^255` for any 256-bit `n`. The bit loop is therefore exact
   for every nonzero denominator. This is noted for scope A, which proves the limb code; this
   scope never divides by more than `2^148`.
7. **Kani's domains are narrower than the statements.** `kani1_final_debit_partition_backed_k16_d6`,
   `kani1_debit_payout_exact_q64_k16_d6` and `kani1_round_trip_never_gains_atoms_k16_d6` fix the
   price to `k * 2^56` (k a u16) and the decimals to 6. `collateral_inverse_fractional_rounding_*`
   fixes `q ≤ 1000` and `k ≤ 16`. `final_debit_partition_exact_cover_and_wide_clamp_*`
   enumerates 5 losses × 4 eligible amounts plus 3 wide cases. The Lean theorems hold for every
   `u64` amount, every `u128` price and decimals 6 to 9.
8. **No counter-example.** In particular, when the collateral is short the cap by the loss
   never binds (`finalDebitPartition_uncovered_zero_iff`: the value of the eligible atoms is
   strictly below the loss), and the open requirement's `ceil(im * 10000 / 5000)` is always
   exactly `2 * im`.

## Fixture replay

`lane-b/scripts/fixture_to_lean.py` (in the run folder, not committed) turns every row of
`tests/fixtures/conversion-kernel-r2.json` for these functions into a Lean `#eval` against
the specifications. Rows for `open_pre_haircut_requirement` and `final_debit_partition` carry
raw prices, so they go through `checkedPriceBounds` first, as the Rust test does
(math.rs:1160). Result: 117 of 117 rows match. One row is skipped: a negative input to the
TypeScript range guard, which has no Rust counterpart.
