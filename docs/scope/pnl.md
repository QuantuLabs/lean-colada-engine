# Scope PNL: price PnL saturates on both sides

Rust: `colada-engine` branch `fix/price-pnl-clamp` at commit `73cfcdd5b0f35d1d71ed9d4246f3bbd2ae4bff78` (from 5a45cbd).
Spec: `ColadaEngine/Spec/Funding.lean` `pricePnl`. Proofs: `ColadaEngine/Proofs/Funding.lean`.

## What changed
`price_pnl_for_quote_notional` (funding.rs:156) ended with
`i64::try_from(pnl.min(i128::from(i64::MAX)))`: a gain above `i64::MAX` saturated, a loss below
`i64::MIN` returned `Overflow`. The function now saturates on both sides:
`i64::try_from(pnl.clamp(i128::from(i64::MIN), i128::from(i64::MAX)))` (funding.rs:177), same
`Result` type and error mapping. `pricePnl` mirrors it: the clamp, then the `try_from` range check
(kept, and proven never to fire). Rust tests added in `tests/funding.rs`
(`price_pnl_for_quote_notional_uses_one_directional_basis`): two losses past `i64::MIN` give
`Ok(i64::MIN)`, two values just inside (`i64::MIN + 2` exact, `i64::MIN + 3` rounded down) are
exact, the gain saturation still holds.

In money terms: a close whose exact loss exceeds `2^63` quote atoms is booked as a loss of exactly
`i64::MIN` instead of failing the transaction; the trader is never charged more than the exact
loss, and never credited more than the exact gain.

| Rust function | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| funding.rs:156 `price_pnl_for_quote_notional` | `pricePnl` | `pricePnl_closed`, `pricePnl_ok`, `pricePnl_ok_of_close_le`, `pricePnl_clamp`, `pricePnl_loss_saturates`, `pricePnl_gain_saturates`, `pricePnl_floor` | proven | `price_pnl_one_directional_rounding` (Kani: size, exit ≤ 256, entry 100; Lean: every `u64` close, entry, exit and every sign), `kani1_wide_price_pnl_rounding_entry100` |

Every theorem assumes only non-zero inputs (else `InvalidInput`, funding.rs:162) and `u64` prices.

- `pricePnl_closed`: closed form. Fails only when `(exec - entry) * signedClose` leaves `i128`
  (the `checked_mul`, funding.rs:173; the `checked_sub` of two `u64` never fails); otherwise
  `.ok` of `num / entry` (floor) clamped to `[i64::MIN, i64::MAX]`.
- `pricePnl_ok` (a): `(∃ v, pricePnl … = .ok v) ↔ inI128 num` — the exact condition; the final
  conversion never yields `Overflow`, in either direction.
- `pricePnl_ok_of_close_le`: with `closeAbs ≤ 2^63` (a close no larger than an `i64`
  position), the function always returns a value. The engine crate has no caller of the function,
  so this is stated as a condition, not derived from a caller.
- `pricePnl_clamp` (b): for any `q` with `q * entry ≤ num < (q + 1) * entry` (the exact floor,
  characterised without `/`), the result is `q` clamped to `[i64::MIN, i64::MAX]`.
- `pricePnl_loss_saturates` (c): `inI128 num` and `num < i64::MIN * entry` ⇒ `.ok i64::MIN`.
- `pricePnl_gain_saturates`: `inI128 num` and `(i64::MAX + 1) * entry ≤ num` ⇒ `.ok i64::MAX`.
- `pricePnl_floor` (repaired): `v * entry ≤ num` unless `v = i64::MIN`, `num < (v + 1) * entry`
  unless `v = i64::MAX`, and `v` is an `i64`.

## Differential test
`scripts/diff-check.sh` against the fixed engine copy (73cfcdd): functions 54/54, 1,080,000 rows,
0 mismatches. Of the 20,000 `price_pnl_for_quote_notional` rows, 559 return `Ok(i64::MIN)` (the
region below `i64::MIN`, an `Overflow` before the change), 575 return `Ok(i64::MAX)`, 189 return
`Overflow` (the `checked_mul`), 7,931 `InvalidInput`. The vector header still reads
`engine_commit 5a45cbd` (a constant in `diff/src/main.rs`); the crate built is the fixed copy. The
generator (`diff/src/gen.rs` `g_price_pnl`) labels the branch `ovf_low` for a floor below
`i64::MIN` (large `u64` closes with exits far below entry), so that region is drawn; its label name
predates the change and now covers the saturated-low result.

## Open
None.

## Axioms
`#print axioms` for each of the seven theorems: `[propext, Classical.choice, Quot.sound]`. No
`bv_decide`, no `native_decide`, no `sorry`.

## Differences found between the Rust and the earlier draft or the Kani statements
1. The Kani harness `price_pnl_one_directional_rounding` unwraps the result on its narrow domain;
   it is unaffected by the change (no value there approaches `i64::MIN`) and was not edited.
2. `docs/scope/c.md` difference 4 describes the 5a45cbd behaviour (loss below `i64::MIN` errors);
   with this change it no longer applies.
