# Scope A: the 256-bit integer and the Q64 price multiplication

Rust: `colada-engine/src/math.rs` at commit 5a45cbd. Three layers:

- `ColadaEngine/Spec/U256.lean`, `ColadaEngine/Spec/Q64.lean`: executable specifications on `Nat`
  (what the differential test runs).
- `ColadaEngine/Limbs/U256.lean`: a limb-for-limb mirror of the Rust (four `UInt64` limbs, the
  same carries, the same division loop and early exits; `u128` intermediates are `Nat`, each
  proved below `2^128`).
- `ColadaEngine/Proofs/U256.lean`, `ColadaEngine/Proofs/Q64.lean`: the mirror returns exactly
  what the specification says (value and error) for every input, plus closed forms.

No `bv_decide`, no `sorry`, no extra axiom: every theorem uses only `propext`,
`Classical.choice`, `Quot.sound` (Lean's standard three) or a subset.

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `U256::from_u64` (math.rs:39) | `Spec.fromU64` | `fromU64_refines` | proven | – |
| `U256::from_u128` (math.rs:43) | `Spec.fromU128` | `fromU128_refines` | proven | – |
| `U256::from_limbs_le` (math.rs:47) | `Spec.fromLimbsLe` | `fromLimbsLe_refines` | proven | – |
| `U256::compare` (math.rs:51) | `Spec.compare` | `compare_refines` | proven | – |
| `U256::checked_add` (math.rs:61) | `Spec.checkedAdd` | `checkedAdd_refines`, `addStep_no_u128_overflow` | proven | `u256_add_and_double_carry_overflow` (add half, every value) |
| `U256::checked_sub` (math.rs:75) | `Spec.checkedSub` | `checkedSub_refines` | proven | – |
| `U256::checked_mul_u64` (math.rs:95) | `Spec.checkedMulU64` | `checkedMulU64_refines`, `mulStep_no_u128_overflow` | proven | `u256_add_and_double_carry_overflow` (double half, every value and every factor) |
| `U256::checked_mul_u128` (math.rs:109) | `Spec.checkedMulU128` | `checkedMulU128_refines`, `checkedMulU128_eq` | proven | – |
| `U256::checked_shl_64` (math.rs:115) | `Spec.checkedShl64` | `checkedShl64_refines` | proven | – |
| `U256::bit` (math.rs:122) | `Spec.bit` | `bit_refines`, `testBit_toNat` | proven (index < 256, the only indexes the division uses) | – |
| `U256::div_rem_bounded` (math.rs:126) | `Spec.divRemBounded` | `divRemBounded_refines`, `divLoop_correct`, `significantBits_spec`, `shl1_toNat`, `orBit_toNat` | proven, fast path and bit loop, every numerator and divisor | `kani1_div_rem_fast_path_exact_all_u128`, `kani1_div_rem_slow_n136_d8`, `kani1_div_rem_exact_all_n_by_10000` (all KILLED-TIMEOUT in FORMAL-KANI2/3) |
| `U256::div_ceil_bounded` (math.rs:175) | `Spec.divCeilBounded` | `divCeilBounded_refines`, `divCeilBounded_eq`, `ceilDiv_eq` | proven | `u256_top_limb_division_ceil_and_zero_denominator` (every value, not k ≤ 7 only) |
| `U256::try_u64` (math.rs:184) | `Spec.tryU64` | `tryU64_refines` | proven | narrowing half of `authenticated_cap_and_u256_narrowing_full_limbs` |
| `mul_q64_floor` (math.rs:192) | `Spec.mulQ64Floor` | `mulQ64Floor_eq`, `mulQ64Floor_refines`, `mulQ64_brackets_exact` | proven | `q64_floor_ceil_bounded_product` (every u128 pair, not a, b ≤ 16), `kani1_mul_q64_floor_ceil_exact_all_u128`, `kani1_mul_q64_exact_l128_r8` |
| `mul_q64_ceil` (math.rs:204) | `Spec.mulQ64Ceil` | `mulQ64Ceil_eq`, `mulQ64Ceil_refines`, `mulQ64_floor_le_ceil`, `mulQ64_ceil_eq_floor_iff`, `mulQ64_ceil_ok_floor_ok`, `mulQ64_boundary_floor_ok_ceil_refused` | proven | same, plus `q64_narrowing_boundary_floor_ceil_split` (its witness is `mulQ64_boundary_floor_ok_ceil_refused`) |

What the main results say, in money terms:

- `divRemBounded_refines`: for every 256-bit numerator `N` and divisor `D`, the limb division
  returns `(N / D, N mod D)` when `D ≠ 0` and `ZeroDenominator` when `D = 0`, and nothing else.
  Every quote, debit and payout computed through it is the exact floor (or, via
  `divCeilBounded_eq`, the exact ceiling): no rounding in the user's favour can come from the
  division itself.
- `checkedMulU128_eq`: the three-step `u128` multiply never refuses a product that fits.
- `mulQ64Floor_eq` / `mulQ64Ceil_eq`: `⌊l·r/2^64⌋` / `⌈l·r/2^64⌉` exactly, `InvalidNarrowing`
  exactly when that is `2^128` or more, `ZeroPrice` exactly for a zero operand.
- `mulQ64_brackets_exact`: `floor·2^64 ≤ l·r < floor·2^64 + 2^64` and
  `l·r ≤ ceil·2^64 < l·r + 2^64`: the floor never credits more than the exact product, the
  ceiling never charges less, each off by under one unit.
- `mulQ64_floor_le_ceil`, `mulQ64_ceil_eq_floor_iff`: `floor ≤ ceil ≤ floor + 1`, equal exactly
  when `2^64` divides `l·r`.

Kani harness names: the five plain names are in `colada-engine/tests/kani.rs` at 5a45cbd; the
`kani1_*` names are the FORMAL-KANI2/3 harnesses (their `result.md`), whose sources were not in
the read-only folders given to this lane; they target the program's copy of `math.rs`, which
the Aristotle report states is the same code as the engine's. The Lean mirror follows the
engine crate only.

## Open

None of the mission items is open. Not attempted (outside this scope, listed for whoever picks
them up):

- The callers of the division (`quote_e6_floor_wide`, the debit/payout conversions, the final
  debit partition) are specified in other scope files; with `divRemBounded_refines` they can
  rewrite every `div_rem_bounded` call to `N / D`, `N mod D`.
- `bit` for an index ≥ 256: the Rust panics (array index out of bounds); the mirror returns
  `false`. No caller reaches it (`significantBits_spec` bounds the loop to 256).

## Axioms

`#print axioms` (scratch file under the lane TMPDIR) for every public theorem:

| Theorem | Axioms |
|---|---|
| `fromU64_refines`, `fromLimbsLe_refines` | propext |
| `fromU128_refines`, `compare_refines`, `checkedMulU128_eq`, `testBit_toNat`, `shl1_toNat`, `addStep_no_u128_overflow`, `ceilDiv_eq`, `divCeilBounded_eq`, `mulQ64Floor_eq`, `mulQ64Ceil_eq`, `mulQ64_ceil_ok_floor_ok` | propext, Quot.sound |
| `tryU64_refines`, `checkedAdd_refines`, `checkedSub_refines`, `checkedMulU64_refines`, `checkedShl64_refines`, `checkedMulU128_refines`, `mulStep_no_u128_overflow`, `bit_refines`, `orBit_toNat`, `divLoop_correct`, `significantBits_spec`, `divRemBounded_refines`, `divCeilBounded_refines`, `mulQ64_brackets_exact`, `mulQ64_floor_le_ceil`, `mulQ64_ceil_eq_floor_iff`, `mulQ64Floor_refines`, `mulQ64Ceil_refines` | propext, Classical.choice, Quot.sound |
| `mulQ64_boundary_floor_ok_ceil_refused` | none |

`bv_decide` is not used anywhere in this scope (so no `Lean.ofReduceBool` / compiler trust).

## Differences found between the Rust and the earlier draft or the Kani statements

1. **The `U256Overflow` exit of `div_rem_bounded` (math.rs:153-155) is unreachable.** The draft
   (`formal-aristotle2/lemmas/Colada.lean`, `div_rem_bounded_exact` with hypothesis
   `d < 2^255`, and `div_rem_bounded_errors_only` with the case `2^255 ≤ d ∧ e = U256Overflow`)
   and the Aristotle report (§ "div_rem_bounded … errors with U256Overflow only if … the
   denominator exceeds 2^255") both assume the division can refuse a huge divisor. It cannot: at
   the start of the iteration for bit `k` the remainder is `(N / 2^(k+1)) mod D ≤ N / 2 < 2^255`,
   so its top bit is always clear (`divLoop_correct`, `top_bit_clear`). The division is exact for
   every non-zero 256-bit divisor; "bounded" restricts nothing. The `checked_add(ONE)` and
   `checked_sub` inside the loop can never fail either (the shifted remainder is even, and the
   subtraction only runs when the remainder is ≥ the divisor). Not a bug: dead defensive code.
2. **`div_ceil_bounded`'s checked `+1` can never overflow** (`divCeilBounded_eq`): a non-zero
   remainder implies `D ≥ 2`, so the quotient is below `2^255`.
3. **`checked_mul_u128`'s three checked steps never refuse a product that fits**
   (`checkedMulU128_eq`), so inside `mul_q64_floor` / `mul_q64_ceil` (u128 × u128 < 2^256) the
   `U256Overflow` path is unreachable and their only refusals are `ZeroPrice` and
   `InvalidNarrowing`, as the specification states.
4. The draft's `mul_q64_exact` assumed both operands non-zero and gave no error case for the
   ceiling; the Rust refuses a zero operand with `ZeroPrice` and refuses the ceiling with
   `InvalidNarrowing` exactly when `⌈l·r/2^64⌉ ≥ 2^128`, which can happen while the floor
   succeeds (`mulQ64_boundary_floor_ok_ceil_refused`). Both are covered by the closed forms.
5. Line numbers: the draft cites `math.rs:128` (division) and `:194/:206` (Q64); in the engine
   crate at 5a45cbd they are `:126`, `:192`, `:204` (the draft read the program's copy).

No counter-example to any Rust property was found.
