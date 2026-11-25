# Scope W: small coverage gaps in the shared base, U256, funding and I128 files

Coverage on `main` before: 224/465. After this scope: 251/465 (math 88/94, funding 22/22, i128 88/88).

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| `math.rs:5` `CollateralAtoms` | `Spec/Basic.lean` `CollateralAtoms`, `CollateralAtoms.InRange` (≤ `u64::MAX`) | none | proven (definition) | none |
| `math.rs:6` `QuoteE6` | `QuoteE6`, `QuoteE6.InRange` (≤ `u64::MAX`) | none | proven (definition) | none |
| `math.rs:7` `QuoteE6Wide` | `QuoteE6Wide`, `QuoteE6Wide.InRange` (≤ `2^256 - 1`) | none | proven (definition) | none |
| `math.rs:8` `SignedQuoteE6` | `SignedQuoteE6`, `SignedQuoteE6.InRange` (i128 range) | none | proven (definition) | none |
| `math.rs:9` `PriceQ64` | `PriceQ64`, `PriceQ64.InRange` (≤ `u128::MAX`) | none | proven (definition) | none |
| `math.rs:35` `U256::ZERO` | `Spec/U256.lean` `Spec.ZERO`; `Limbs/U256.lean` `Limbs.U256.ZERO` | `Limbs.U256.ZERO_toNat` | proven | none (Kani used the constant inside the division harnesses) |
| `math.rs:36` `U256::ONE` | `Spec.ONE`; `Limbs.U256.ONE` | `Limbs.U256.ONE_toNat` | proven | none |
| `math.rs:37` `U256::MAX` | `Spec.MAX`; `Limbs.U256.MAX` (new limb constant) | `Limbs.U256.MAX_toNat` | proven | none |
| `funding.rs:11` `Q64_ONE_I128` | `Spec/Funding.lean` `Funding.Q64_ONE_I128` | `Funding.rateCap_eq` (`RATE_CAP = (Q64_ONE_I128 / 10000) * 10`, the Rust funding.rs:14 expression) | proven | none |
| `funding.rs:18–21` `FundingIndexStep` fields | field docstrings on `Funding.IndexStep` + Rust-named projections `IndexStep.cumulative_funding_index_q64_64`, `.funding_rate_q64_64_per_9000_slots`, `.funding_index_pre_division_remainder`, `.last_funding_accrual_slot` | none | proven (definition) | none |
| `i128.rs:791–847` `U128` `type Output = Self` (8 impls) | cited on `Percolator.U128.add/addU128/sub/subU128/mul/mulU128/div/divU128` | none | cited | none |
| `i128.rs:870–910` `I128` `type Output = Self` (6 impls) | cited on `Percolator.I128.add/addI128/sub/subI128/mul/neg` | none | cited | none |

No definition body and no existing theorem was changed.

## Open
- None of the items above. Items still missing in `docs/COVERAGE.md`, owned by other scopes (not touched):
  - `math.rs:221` `compose_confidence_bps`, `math.rs:240` `compose_dispersion_bps`: Compose scope.
  - `math.rs:264` `AuthenticatedQuoteCap`, `math.rs:267` `from_authenticated_parent`, `math.rs:460` `identity_price_bounds_by_address_equality`: Identity scope.
  - `math.rs:526` `SECURE_IM_FLOOR_BPS`: Secure scope.
  - `percolator/src/colada.rs`: 208 items: Percolator scopes (Accounts, Types, …).
- Stale citations listed by the report are all in `Spec/Secure.lean` (`math.rs:582→589`, `629→633`, `625→629`): Secure scope, not corrected here. None of the files of this scope had a stale citation.
- Inner citations in this scope's files (`Convert.overflowToEnvelope` at `math.rs:336` inside `atom_ratio_wide`; `Discovery.tooShort` at `discovery.rs:124` inside `overlap`) are deliberate sub-computations, left as they are.

## Axioms
`#print axioms` (scratch file under the lane TMPDIR):
- `ColadaEngine.Limbs.U256.ZERO_toNat`: no axioms
- `ColadaEngine.Limbs.U256.ONE_toNat`: no axioms
- `ColadaEngine.Limbs.U256.MAX_toNat`: no axioms
- `ColadaEngine.Funding.rateCap_eq`: no axioms

## Differences found between the Rust and the earlier draft or the Kani statements
- None in arithmetic. One tooling note: `scripts/coverage.sh` does not read docstrings on structure fields, so a Lean field renamed from its Rust name (as in `Funding.IndexStep`) is only paired through a declaration citing the field; the Rust-named projections above serve that purpose and give the differential test the Rust field names.
