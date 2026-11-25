# Scope V: the money theorems carried down to the limb code

`Limbs/Convert.lean` and `Limbs/Secure.lean` rewrite the conversions of `math.rs:286-458` and the
secure fill of `math.rs:582-627` call for call on `Limbs.U256`, the limb-for-limb mirror of the
Rust `U256`: the same `from_u64`, `from_u128`, `checked_mul_u64`, `checked_mul_u128`,
`checked_shl_64`, `div_rem_bounded`, `div_ceil_bounded`, `compare` and `try_u64` calls, in the same
order, with the same early returns, the same `map_err`, `unwrap_or` and `map_or`.
`Proofs/ConvertRefines.lean` and `Proofs/SecureRefines.lean` prove each one returns exactly what
its `Nat` specification returns, value and error variant, for every input of the Rust types
(`u8` decimals are `UInt8`, `u64` amounts are `UInt64`, `U256` values are `Limbs.U256`).
The one hypothesis of every refinement is that a Rust `u128` (a Q64.64 price, the reference
`ref_q32`) is below `2 ^ 128`: that is the Rust type, not a restriction.

Together with `Proofs/U256.lean` (every limb operation equals its `Nat` meaning), this replaces
"0 mismatch on 1,000,000 differential rows" by a proof: the limb code and the specification are
the same function on every input.

| Rust function (math.rs) | Limb mirror | Specification | Refinement | Status | Kani harness it settles (refinement + the specification theorem named in the corollary table) |
|---|---|---|---|---|---|
| `collateral_scale` :287 | `Limbs.collateralScale` | `collateralScale` | `collateralScale_refines` | proven | `conversion_validation_precedence` (error order, with `conversions_invalid_decimals` / `conversions_zero_price` on the specification) |
| `quote_e6_floor_wide` :310 | `Limbs.quoteE6FloorWide` | `quoteE6FloorWide` | `quoteE6FloorWide_refines` | proven | `kani1_quote_floor_exact_all_d6`, `identity_quote_exact` (Kani: amounts 1..10000; here every `u64`, `limb_identity_quote`), `kani1_wide_identity_quote_exact_u64` |
| `atom_ratio_wide` :326 | `Limbs.atomRatioWide`, `Limbs.envelope` | `atomRatioWide` | `atomRatioWide_refines` | proven | (helper) |
| `atoms_debit_ceil_wide` :346 | `Limbs.atomsDebitCeilWide` | `atomsDebitCeilWide` | `atomsDebitCeilWide_refines` | proven | `kani1_debit_payout_exact_q64_k16_d6`, `collateral_inverse_fractional_rounding_debit_*` |
| `atoms_payout_floor_wide` :355 | `Limbs.atomsPayoutFloorWide` | `atomsPayoutFloorWide` | `atomsPayoutFloorWide_refines` | proven | `kani1_debit_payout_exact_q64_k16_d6`, `kani1_wide_inverse_rounding_k3_d6`, `collateral_inverse_fractional_rounding_*` |
| `credited_quote_e6_wide` :364 | `Limbs.creditedQuoteE6Wide` | `creditedQuoteE6Wide` | `creditedQuoteE6Wide_refines` | proven | `collateral_fractional_value_haircut_and_impairment_*` (credit part) |
| `cap_quote_wide` :376 | `Limbs.capQuoteWide` | `capQuoteWide` | `capQuoteWide_refines` | proven | `authenticated_cap_and_u256_narrowing_full_limbs` (cap part) |
| `open_pre_haircut_requirement` :387 | `Limbs.openPreHaircutRequirement` | `openPreHaircutRequirement` | `openPreHaircutRequirement_refines` | proven | `open_allocation_availability_and_narrowing*` |
| `final_debit_partition` :412 | `Limbs.finalDebitPartition` | `finalDebitPartition` | `finalDebitPartition_refines` | proven | `kani1_final_debit_partition_backed_k16_d6`, `kani1_final_debit_partition_conserves_all`, `final_debit_partition_exact_cover_and_wide_clamp_*` |
| `displayed_subatom_impairment_bound_quote_e6` :450 | `Limbs.displayedSubatomImpairmentBoundQuoteE6` | `displayedSubatomImpairmentBoundQuoteE6` | `displayedSubatomImpairmentBoundQuoteE6_refines` | proven | `collateral_fractional_value_haircut_and_impairment_*` (bound part) |
| `checked_secure_fill` :612 | `Limbs.checkedSecureFill` | `Secure.checkedFill` | `checkedSecureFill_refines` | proven | `secure_fill_checked_directional_rounding_bounds_*` (value and error, every input) |
| `secure_fill` :582 | `Limbs.secureFill` | `Secure.fill` | `secureFill_refines` | proven | same harnesses, saturating path |

Corollaries on the limb functions (each transports a theorem of `Proofs/Rounding.lean`,
`Proofs/Partition.lean` or `Proofs/Secure.lean` through the refinement):

| Corollary | Money statement | Source theorem |
|---|---|---|
| `limb_quote_rounds_down` | the quote value of atoms is never above their exact value | `quoteE6FloorWide_rounds_down` |
| `limb_payout_never_overpays` | atoms paid for a quote are worth at most that quote | `atomsPayoutFloorWide_rounds_down` |
| `limb_debit_always_covers` | atoms debited for a quote are worth at least that quote | `atomsDebitCeilWide_rounds_up` |
| `limb_credit_rounds_down` | the margin credit is at most half the atoms' exact value | `creditedQuoteE6Wide_rounds_down` |
| `limb_partition_conserves` | covered + uncovered = loss | `finalDebitPartition_conserves` |
| `limb_partition_debit_le_eligible` | never more atoms debited than eligible | `finalDebitPartition_debit_le_eligible` |
| `limb_partition_covered_backed` | the covered loss is backed by the debited atoms at `p_lo` | `finalDebitPartition_covered_backed` |
| `limb_open_requirement_exact` | the open requirement is twice the margin and the fewest atoms whose credit reaches it | `openPreHaircutRequirement_exact` |
| `limb_display_bound` | the display bound is one atom at `p_hi`, rounded up | `displayedSubatomImpairmentBoundQuoteE6_bounds` |
| `limb_round_trip_never_gains_atoms` | atoms → quote → atoms never gains atoms | `round_trip_atoms` |
| `limb_identity_quote` | at the identity price every `u64` amount is valued exactly | `quoteE6FloorWide_identity` |
| `limb_fill_eq_checked` | `secure_fill` and `checked_secure_fill` give the same price whenever the checked one succeeds | `Secure.fill_eq_checked` |

## Where the Rust's intermediate checks differ from the specification's, and why it never shows

- `checked_mul_u128` is three checked steps (`a·lo`, `a·hi`, `<<64`, add), each able to refuse;
  the specification checks the full product once. `checkedMulU128_eq` (main) shows no step can
  refuse while the full product fits; `mulU128` here composes it with the limb refinement.
- `div_ceil_bounded` adds one with a checked add; the specification's `divCeil` has no such check.
  `divCeilBounded_eq` (main) shows the add never overflows for a 256-bit numerator; `divCeil` here
  composes it with the limb refinement.
- `div_rem_bounded`'s `U256Overflow` exit in the bit loop: dead code (`divRemBounded_refines`).
- `secure_fill`'s `unwrap_or(U256::MAX)` after the first division and its `map_or(s, ...)` /
  `map_or(Ok(1), ...)`: dead code, both divisors (`max(p, 1)` and `2^32`) are nonzero
  (`secureFill_refines`). Its only saturations are the product overflow and the `u64` narrowing.
- `u128::from(p) << 32` never drops a bit (`p < 2^64`) and `s = max/min(pq, ref)` is below `2^128`,
  so `U256::from_u128(s)` keeps it.

## Open

None in this scope.

## Axioms

`#print axioms` for every theorem above (scratch file outside the repository):
`propext, Classical.choice, Quot.sound` for all, except `capQuoteWide_refines` (`propext,
Quot.sound`). No `bv_decide`, no `native_decide`, no `Lean.ofReduceBool`.

## Differences found between the Rust and the earlier draft or the Kani statements

- None between the limb code and the specification: every refinement holds on every input.
- Modelling note: the limb `capQuoteWide` returns the low limb `value.0[0]` below the cap, as the
  Rust does; the specification states it as `value % 2^64` (`l0_eq` proves they agree).
- Modelling note: Rust's `pq.max(ref_q32)` returns the second argument on a tie and Lean's `max`
  the first; on naturals the value is the same, so no difference can show.
