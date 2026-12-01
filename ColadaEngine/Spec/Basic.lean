/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

/-!
# Constants, error type and integer bounds of the engine

Shared constants, the engine's error type and the integer bounds every specification uses.
Rust source: colada-engine/src/math.rs (constants, `MathError`).
-/

namespace ColadaEngine

/-- `Q64_ONE`: prices are Q64.64 fixed point. -/
def Q64 : Nat := 2 ^ 64
/-- `SECURE_ONE_Q32` / `Q32_ONE_I64`. -/
def Q32 : Nat := 2 ^ 32
/-- `QUOTE_E6_SCALE`: quote amounts carry six decimals. -/
def E6 : Nat := 1000000
/-- `BPS_DENOMINATOR`. -/
def BPS : Nat := 10000
/-- `COLLATERAL_FACTOR_BPS`: token margin is credited at 50 %. -/
def CF_BPS : Nat := 5000

/-- `u64::MAX`, the largest value of a Rust `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1
/-- `u128::MAX`, the largest value of a Rust `u128`. -/
def U128_MAX : Nat := 2 ^ 128 - 1
/-- `U256::MAX`, the largest value of the engine's 256-bit integer. -/
def U256_MAX : Nat := 2 ^ 256 - 1

/-- `math.rs:5` `CollateralAtoms` (`u64`): a token collateral amount in the mint's smallest unit. -/
abbrev CollateralAtoms := Nat
/-- The values a Rust `CollateralAtoms` can hold: `0 ≤ x ≤ u64::MAX`. -/
abbrev CollateralAtoms.InRange (x : CollateralAtoms) : Prop := x ≤ U64_MAX

/-- `math.rs:6` `QuoteE6` (`u64`): a quote (USD) amount with six decimals. -/
abbrev QuoteE6 := Nat
/-- The values a Rust `QuoteE6` can hold: `0 ≤ x ≤ u64::MAX`. -/
abbrev QuoteE6.InRange (x : QuoteE6) : Prop := x ≤ U64_MAX

/-- `math.rs:7` `QuoteE6Wide` (`U256`): a quote amount with six decimals widened to 256 bits for
intermediate products. -/
abbrev QuoteE6Wide := Nat
/-- The values a Rust `QuoteE6Wide` can hold: `0 ≤ x ≤ 2^256 - 1`. -/
abbrev QuoteE6Wide.InRange (x : QuoteE6Wide) : Prop := x ≤ U256_MAX

/-- `math.rs:8` `SignedQuoteE6` (`i128`): a signed quote amount with six decimals (a profit or
a loss). -/
abbrev SignedQuoteE6 := Int
/-- The values a Rust `SignedQuoteE6` can hold: `-2^127 ≤ x ≤ 2^127 - 1`. -/
abbrev SignedQuoteE6.InRange (x : SignedQuoteE6) : Prop := -2 ^ 127 ≤ x ∧ x ≤ 2 ^ 127 - 1

/-- `math.rs:9` `PriceQ64` (`u128`): a price in Q64.64 fixed point (`Q64` is 1). -/
abbrev PriceQ64 := Nat
/-- The values a Rust `PriceQ64` can hold: `0 ≤ x ≤ u128::MAX`. -/
abbrev PriceQ64.InRange (x : PriceQ64) : Prop := x ≤ U128_MAX

/-- `MathError`, same variants and order as the Rust enum. -/
inductive MathError where
  | invalidDecimals
  | zeroPrice
  | invertedPriceBounds
  | defaultValueRejected
  | identityAddressMismatch
  | outOfEnvelope
  | u256Overflow
  | u256Underflow
  | zeroDenominator
  | invalidNarrowing
  | insufficientFreeAtoms
  deriving DecidableEq, Repr

/-- Ceiling division on naturals, `0` when the divisor is `0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

end ColadaEngine
