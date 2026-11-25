# Differential vectors

`diff/` (crate `colada-engine-vectors`) calls every public function of the five modules of
[colada-engine](https://github.com/QuantuLabs/colada-engine) at commit `5a45cbd` and records
each input and the exact Rust result. A checker runs the Lean specification on every input and
must obtain the same output, error variant included.

```
git clone https://github.com/QuantuLabs/colada-engine ../colada-engine   # next to this repository
scripts/diff-vectors.sh                     # 20,000 vectors per function into diff/vectors/
scripts/diff-vectors.sh --count 200000      # more
scripts/diff-vectors.sh --only funding.     # files whose name contains the text
scripts/diff-vectors.sh --sample diff/sample  # also refresh the committed samples + COVERAGE.md
```

The build is offline and has no dependency besides the engine (path `../../colada-engine` from
`diff/`). It uses `overflow-checks = true`, as the engine's own `release` and `sbf` profiles do,
so an arithmetic overflow in the Rust is a panic and is recorded as one (see `panic` below).

`diff/vectors/*.jsonl` are not committed; `diff/sample/` holds, per function, the header and 20
vectors (the first vector of each outcome first), and `diff/sample/COVERAGE.md` the count of
every outcome. `diff/formula_check.py` checks closed-form formulas against the full vectors.

## File format

One file per function: `diff/vectors/<module>.<function>.jsonl`, or
`<module>.<Type>.<method>.jsonl` for a method. JSON Lines, UTF-8.

Line 1, the header:

```json
{"seed":"<u64>","function":"<module>.<function>","engine_commit":"5a45cbd","count":"<N>"}
```

`seed` is the FNV-1a 64 hash of the `function` string and seeds a xorshift64 generator
(`x ^= x << 13; x ^= x >> 7; x ^= x << 17`), so every file is reproducible bit for bit.

Lines 2..N+1, one vector each:

```json
{"in": {<parameter>: <value>, ...}, "out": <outcome>}
```

### Values

| Rust type | JSON |
|---|---|
| `u8 u16 u32 u64 usize u128 i64 i128` | decimal string, `-` for negatives: `"18446744073709551616"`, `"-5"` |
| `U256` | ONE decimal string of the 256-bit value (limbs are little-endian inside the Rust) |
| `bool` | `true` / `false` |
| `[u8; 32]` | array of 32 decimal strings |
| tuple `(A, B)` | array `[A, B]` |
| `Option<(u32, u32)>` (`Support`) | `null` for `None`, `["start","end"]` for `Some` |
| struct | object with the Rust field names |
| unit enum (`SecureStepMode`) | variant name string: `"Fresh"`, `"Open"`, `"Frozen"` |
| `()` | `null` |

Parameter names are the Rust parameter names; a method's receiver is `"self"`.

### Outcomes

| `out` | meaning |
|---|---|
| `{"ok": V}` | `Ok(V)` for a function returning `Result`, or the plain return value of an infallible function |
| `{"err": "Variant"}` | `Err(Variant)`; the name of the error enum is the module's (`MathError`, `FundingError`, `MarginError`, `SolvencyError`, `DiscoveryError`) |
| `{"panic": "message"}` | the Rust panicked (overflow check or `clamp` assertion). The message is the text before its first `.`, e.g. `"attempt to multiply with overflow"`, `"min > max"`. Only `math.secure_reference_step` and `math.secure_breaker_allows_open` panic, and only when `ref_q32 > SECURE_P_MAX_Q32` (= (2^64 − 1)·2^32) |

A checker should treat a `panic` vector as "outside the specification's domain": the
specification must either have a precondition that excludes the input or model the panic.

### Constants used below

`Q64 = 2^64`, `Q32 = 2^32`, `E6 = 1,000,000`, `scale(d) = 10^d` for `d ∈ {6,7,8,9}`,
`P_MAX = (2^64 − 1)·2^32`.

## Functions

The input fields of each file, in order, then the shape of `ok`. Types are the Rust types.
"err:" lists every variant the function can return (all are hit by the default 20,000 vectors).

### math (MathError)

| file | `in` | `ok` | err |
|---|---|---|---|
| `math.U256.from_u64` | `value: u64` | U256 | – |
| `math.U256.from_u128` | `value: u128` | U256 | – |
| `math.U256.from_limbs_le` | `value: [u64;4]` as array of 4 decimal strings, least significant first | U256 | – |
| `math.U256.checked_add` | `self: U256`, `rhs: U256` | U256 | U256Overflow |
| `math.U256.checked_mul_u64` | `self: U256`, `rhs: u64` | U256 | U256Overflow |
| `math.U256.div_ceil_bounded` | `self: U256`, `denominator: U256` | U256 | ZeroDenominator |
| `math.U256.try_u64` | `self: U256` | u64 | InvalidNarrowing |
| `math.mul_q64_floor` | `left: u128`, `right: u128` | u128 | ZeroPrice, InvalidNarrowing |
| `math.mul_q64_ceil` | `left: u128`, `right: u128` | u128 | ZeroPrice, InvalidNarrowing |
| `math.compose_confidence_bps` | `point: u128`, `lower: u128`, `upper: u128` | u16 | InvertedPriceBounds, InvalidNarrowing, OutOfEnvelope |
| `math.compose_dispersion_bps` | `left: u16`, `right: u16` | u16 | OutOfEnvelope |
| `math.AuthenticatedQuoteCap.from_authenticated_parent` | `value: u64` | u64 (the wrapped value) | – |
| `math.checked_price_bounds` | `p_lo: u128`, `p_hi: u128` | `{"p_lo": u128, "p_hi": u128}` | ZeroPrice, InvertedPriceBounds |
| `math.quote_e6_floor_wide` | `atoms: u64`, `price_q64: u128`, `collateral_decimals: u8` | U256 | InvalidDecimals, ZeroPrice |
| `math.atoms_debit_ceil_wide` | `quote_e6_wide: U256`, `price_q64: u128`, `collateral_decimals: u8` | U256 | InvalidDecimals, ZeroPrice, OutOfEnvelope |
| `math.atoms_payout_floor_wide` | same as above | U256 | InvalidDecimals, ZeroPrice, OutOfEnvelope |
| `math.credited_quote_e6_wide` | `atoms: u64`, `p_lo_q64: u128`, `collateral_decimals: u8` | U256 | InvalidDecimals, ZeroPrice |
| `math.cap_quote_wide` | `value: U256`, `authenticated_cap: u64` (the value wrapped in `AuthenticatedQuoteCap`) | u64 | – |
| `math.open_pre_haircut_requirement` | `initial_margin_quote_e6: u64`, `prices: {"p_lo","p_hi"}`, `collateral_decimals: u8`, `free_atoms: u64` | `{"required_pre_haircut_quote_e6_wide": U256, "required_allocation_atoms": u64}` | InvalidDecimals, InvalidNarrowing, InsufficientFreeAtoms |
| `math.final_debit_partition` | `loss_quote_e6: u64`, `prices: {"p_lo","p_hi"}`, `collateral_decimals: u8`, `eligible_atoms: u64` | `{"theoretical_debit_atoms_wide": U256, "debited_atoms": u64, "covered_loss_quote_e6": u64, "uncovered_loss_quote_e6": u64}` | InvalidDecimals |
| `math.displayed_subatom_impairment_bound_quote_e6` | `prices: {"p_lo","p_hi"}`, `collateral_decimals: u8` | U256 | InvalidDecimals |
| `math.identity_price_bounds_by_address_equality` | `collateral_mint: [u8;32]`, `quote_mint: [u8;32]`, `authenticated_mint_decimals: u8` | `{"p_lo": u128, "p_hi": u128}` | DefaultValueRejected, IdentityAddressMismatch, InvalidDecimals |
| `math.funded_net_and_capped` | `size: i64`, `entry: u64`, `exit: u64`, `checkpoint: i128`, `current: i128`, `allocated_quote_e6: u64`, `credit_funding: bool` | `[raw: i128, capped: i128]` | OutOfEnvelope |
| `math.secure_reference_step` | `r: {"lifted": bool, "ref_q32": u128, "slot": u64, "unix": i64}`, `p: u64`, `slot: u64`, `unix: i64`, `mode: "Fresh"\|"Open"\|"Frozen"` | `{"lifted","ref_q32","slot","unix"}` | – (panics, see above) |
| `math.secure_fill` | `x: u64`, `p: u64`, `ref_q32: u128`, `buy: bool` | u64 | – |
| `math.checked_secure_fill` | `x: u64`, `p: u64`, `ref_q32: u128`, `buy: bool` | u64 | InvalidNarrowing |
| `math.secure_breaker_allows_open` | `p: u64`, `ref_q32: u128`, `buy: bool` | bool | – (panics, see above) |

`prices` is a `PriceBoundsQ64`. Its fields are private, so the generator builds it with
`checked_price_bounds(p_lo, p_hi)`; every `prices` in the vectors therefore satisfies
`0 < p_lo ≤ p_hi`. The specification of a function taking `PriceBoundsQ64` may assume it.

### funding (FundingError)

| file | `in` | `ok` | err |
|---|---|---|---|
| `funding.clamp_funding_premium_q32` | `premium_q32: i64` | i64 | – |
| `funding.div_i128_trunc_toward_zero` | `numerator: i128`, `denominator: i128` | i128 | Overflow |
| `funding.funding_rate_q64_64_from_premium_q32` | `premium_q32: i64` | i128 | – (the `Result` is never `Err`) |
| `funding.funding_index_step_q64_64` | `cumulative_funding_index_q64_64: i128`, `funding_index_pre_division_remainder: i128`, `last_funding_accrual_slot: u64`, `accrued_slots: u64`, `funding_rate_q64_64_per_9000_slots: i128` | `{"cumulative_funding_index_q64_64": i128, "funding_rate_q64_64_per_9000_slots": i128, "funding_index_pre_division_remainder": i128, "last_funding_accrual_slot": u64, "changed": bool}` | Overflow |
| `funding.funding_pnl_for_signed_size_values` | `signed_size: i64`, `entry_funding_index_q64_64: i128`, `current_funding_index_q64_64: i128`, `carried_remainder_quote_q64_64: u64` | `[pnl: i64, remainder: u64]` | Overflow |
| `funding.div_i128_floor` | `numerator: i128`, `denominator: i128` | i128 | Overflow |
| `funding.price_pnl_for_quote_notional` | `position_size: i64`, `close_abs_size: u64`, `entry_price: u64`, `execution_price: u64` | i64 | InvalidInput, Overflow |

### margin (MarginError)

| file | `in` | `ok` | err |
|---|---|---|---|
| `margin.initial_margin_requirement` | `notional: u64`, `initial_margin_bps: u16` | u64 | Overflow |
| `margin.margin_requirement_ceil` | `notional: u64`, `margin_bps: u16` | u64 | Overflow |
| `margin.validate_requested_initial_margin` | `requested: u16`, `market: u16` | `null` | InitialMarginOutOfRange |
| `margin.margin_pair_admissible` | `initial_margin_bps: u16`, `maintenance_margin_bps: u16`, `max_staleness_secs: i64`, `max_confidence_bps: u16` | bool | – |
| `margin.is_margin_pair_admissible` | `initial_margin_bps: u16`, `maintenance_margin_bps: u16`, `oracle_enabled: bool`, `max_staleness_secs: i64`, `max_confidence_bps: u16`, `template_version: u16` | bool | – |

### solvency (SolvencyError)

| file | `in` | `ok` | err |
|---|---|---|---|
| `solvency.LedgerView.free_user_atoms_total` | `self: {"recognized_raw_atoms", "seed_atoms", "allocated_user_atoms_total", "backing_atoms", "atom_claims_payable_total", "vault_raw_atoms"}` (all u64) | u64 | InvalidAccountData, ArithmeticOverflow |

### discovery (DiscoveryError)

| file | `in` | `ok` | err |
|---|---|---|---|
| `discovery.live_point_cap` | `depth_usdc: u128` | u128 | – |
| `discovery.live_point_market_cap` | `depth_usdc: u128` | u128 | – |
| `discovery.sampled_caps` | `floor_usdc: u128` | `[u128, u128]` | – |
| `discovery.secure_caps` | `floor_usdc: u128` | `[u128, u128]` | – |
| `discovery.point_caps` | `floor_usdc: u128`, `secure_lift: bool` | `[u128, u128]` | – |
| `discovery.sampled_floor_usdc` | `floor: u128`, `lower_x64: u128`, `quote_decimals: u8` | u128 | InvalidInput |
| `discovery.span` | `start: i64`, `end: i64` | `[u32, u32]` | InvalidInput |
| `discovery.meet` | `a: Support`, `b: Support` | Support | – |
| `discovery.overlap` | `legs: [[Support, bool], ...]` (0 to 5 legs; `["4294967295","4294967295"]` is `POINT`) | Support | InvalidInput |
| `discovery.depth_multiple_bps` | `rows: usize` | u128 | – |
| `discovery.depth_budget` | `depth_usd_e6: u128`, `multiple_bps: u128` | u128 | InvalidInput |
| `discovery.floor_cap` | `floor: u128`, `max_oracle_deviation_bps: u16`, `cap_safety_factor: u16` | u128 | InvalidInput, Overflow |
| `discovery.closeout_notional_cap` | `max_trader_open_interest_bps: u16`, `liquidity_basis: u64` | u64 | InvalidConfig, Overflow |
| `discovery.validate_live_notional` | `max_trader_open_interest_bps: u16`, `free_equity: u64`, `kappa_vault_bps: u16`, `max_notional_policy: u128`, `post_abs_notional: u64` | `null` | InvalidConfig, Overflow, BoundsExceeded |

## How inputs are chosen

Per argument, one of: a boundary of the type (0, 1, 2, max, max − 1, every power of two ± up to 3),
an engine constant ± up to 3 (scales 10^6..10^9, 10,000, 5,000, 2^44, Q64, Q32, P_MAX, the funding
dead band 2,147,480 and premium cap 128,848,800, the rate-cap premium 34,359,738, …), a uniform value,
or a uniform value of uniform bit length. Then, per function, a share of the vectors is aimed at each
error threshold read from the Rust: `q·scale` at 2^192 (debit/payout), `left·right` at 2^192 (Q64
multiply), the deviation at 65,535 bps and at 2^64 bps (confidence), `free_atoms` at the requirement
± 3 (open; the requirement is obtained by calling the function), `eligible_atoms` at the theoretical
debit ± 3 (final partition), `recognized` and `vault` at the nonfree sum ± 3 (solvency),
`post_abs_notional` at the computed cap ± 3, `notional` at the `u64` overflow edge for each rate,
denominators at 2^255 ± 3 (division), `p·2^32` at `ref ± ref/20` (breaker), and so on (see
`diff/src/gen.rs`). `diff/sample/COVERAGE.md` lists the outcome and branch tags hit per function.
