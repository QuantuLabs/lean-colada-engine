/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import ColadaEngine.Spec.Basic

/-!
# Conversions between quote amounts and collateral atoms

Conversions between quote amounts (six decimals) and collateral atoms, at a Q64.64 price.
Rust source: colada-engine/src/math.rs:258-410 (commit 5a45cbd).

Every input is a natural number standing for a value of the Rust parameter's type
(`u8`, `u64`, `u128`, or a `U256` read as a number below `2 ^ 256`). The checks below
return the same `MathError` variant as the Rust, in the same order, wherever the
Rust's `U256` arithmetic would fail on such inputs.

`U256::div_rem_bounded` (math.rs:126) has a `U256Overflow` branch, taken when the
remainder has its top bit set at the start of a step. At the step for bit `b` the remainder
is `(n >> (b + 1)) mod d ≤ n >> 1 < 2 ^ 255` for every 256-bit `n`, so that branch is never
taken and the division is exact for every nonzero denominator. `div_ceil_bounded`'s final
`checked_add(ONE)` can only overflow when the quotient is `U256::MAX` with a nonzero
remainder, which needs a denominator of at least 2: it never happens either. Both facts are
about the limb code and are not proved here.
-/

namespace ColadaEngine

/-- `PriceBoundsQ64` (math.rs:258): a pair of Q64.64 prices. Its fields are private in Rust,
    so outside the module it is only built by `checked_price_bounds` (both nonzero,
    `p_lo ≤ p_hi`) or `identity_price_bounds_by_address_equality` (both `2 ^ 64`). -/
structure PriceBoundsQ64 where
  pLo : Nat
  pHi : Nat
  deriving DecidableEq, Repr

/-- `OpenRequirement` (math.rs:273). -/
structure OpenRequirement where
  requiredPreHaircutQuoteE6Wide : Nat
  requiredAllocationAtoms : Nat
  deriving DecidableEq, Repr

namespace Convert

/-- A `U256` result of `checked_mul_u64`, `checked_mul_u128` or `checked_add`: `U256Overflow`
    above `2 ^ 256 - 1`. -/
def checkU256 (x : Nat) : Except MathError Nat :=
  if x ≤ U256_MAX then .ok x else .error .u256Overflow

/-- `U256::checked_shl_64` (math.rs:115): fails when the top limb is nonzero. -/
def shl64 (x : Nat) : Except MathError Nat :=
  if x < 2 ^ 192 then .ok (x * Q64) else .error .u256Overflow

/-- Quotient of `U256::div_rem_bounded` (math.rs:126). -/
def divFloor (n d : Nat) : Except MathError Nat :=
  if d = 0 then .error .zeroDenominator else .ok (n / d)

/-- `U256::div_ceil_bounded` (math.rs:175). -/
def divCeil (n d : Nat) : Except MathError Nat :=
  if d = 0 then .error .zeroDenominator else .ok (ceilDiv n d)

/-- `U256::try_u64` (math.rs:184). -/
def tryU64 (x : Nat) : Except MathError Nat :=
  if x ≤ U64_MAX then .ok x else .error .invalidNarrowing

/-- The `map_err` of `atom_ratio_wide` (math.rs:336): `U256Overflow` becomes `OutOfEnvelope`. -/
def overflowToEnvelope : Except MathError Nat → Except MathError Nat
  | .error .u256Overflow => .error .outOfEnvelope
  | r => r

end Convert

open Convert

/-- `collateral_scale` (math.rs:287): the number of atoms in one whole collateral token;
    only 6 to 9 decimals are admitted. -/
def collateralScale : Nat → Except MathError Nat
  | 6 => .ok 1000000
  | 7 => .ok 10000000
  | 8 => .ok 100000000
  | 9 => .ok 1000000000
  | _ => .error .invalidDecimals

/-- `checked_price_bounds` (math.rs:297): a price band, refused when a bound is zero or the
    band is inverted. -/
def checkedPriceBounds (pLo pHi : Nat) : Except MathError PriceBoundsQ64 :=
  if pLo = 0 ∨ pHi = 0 then .error .zeroPrice
  else if pLo > pHi then .error .invertedPriceBounds
  else .ok ⟨pLo, pHi⟩

/-- `quote_e6_floor_wide` (math.rs:310): the quote value (six decimals) of `atoms` at
    `price`, rounded down: `atoms * price * 10^6 / (scale * 2^64)`. -/
def quoteE6FloorWide (atoms price decimals : Nat) : Except MathError Nat := do
  let scale ← collateralScale decimals
  if price = 0 then throw .zeroPrice
  let n1 ← checkU256 (atoms * price)
  let numerator ← checkU256 (n1 * E6)
  let denominator ← shl64 scale
  divFloor numerator denominator

/-- `atom_ratio_wide` (math.rs:326): the fraction `quote * scale * 2^64 / (price * 10^6)`,
    the number of atoms worth `quote` at `price`, as (numerator, denominator). A numerator
    above `2 ^ 256 - 1` is `OutOfEnvelope`. -/
def atomRatioWide (quote price decimals : Nat) : Except MathError (Nat × Nat) := do
  let scale ← collateralScale decimals
  if price = 0 then throw .zeroPrice
  let numerator ← overflowToEnvelope ((checkU256 (quote * scale)).bind shl64)
  let denominator ← checkU256 (price * E6)
  pure (numerator, denominator)

/-- `atoms_debit_ceil_wide` (math.rs:346): the atoms taken from a user to pay `quote`,
    rounded up. -/
def atomsDebitCeilWide (quote price decimals : Nat) : Except MathError Nat := do
  let (numerator, denominator) ← atomRatioWide quote price decimals
  divCeil numerator denominator

/-- `atoms_payout_floor_wide` (math.rs:355): the atoms paid to a user owed `quote`,
    rounded down. -/
def atomsPayoutFloorWide (quote price decimals : Nat) : Except MathError Nat := do
  let (numerator, denominator) ← atomRatioWide quote price decimals
  divFloor numerator denominator

/-- `credited_quote_e6_wide` (math.rs:364): the margin credit of `atoms` at the low price,
    after the 50 % collateral factor: `floor(floor(value) * 5000 / 10000)`. -/
def creditedQuoteE6Wide (atoms pLo decimals : Nat) : Except MathError Nat := do
  let raw ← quoteE6FloorWide atoms pLo decimals
  let numerator ← checkU256 (raw * CF_BPS)
  divFloor numerator BPS

/-- `cap_quote_wide` (math.rs:376): a wide quote value capped by an authenticated `u64`
    cap. Below the cap the Rust returns the low limb of the value. -/
def capQuoteWide (value cap : Nat) : Nat :=
  if value > cap then cap else value % 2 ^ 64

/-- `open_pre_haircut_requirement` (math.rs:387): to open with initial margin `im`, the
    pre-haircut quote value `ceil(im * 10000 / 5000)` and the atoms needed to back it at
    `p_lo` (rounded up), refused when they exceed `free_atoms`. -/
def openPreHaircutRequirement (im : Nat) (prices : PriceBoundsQ64) (decimals freeAtoms : Nat) :
    Except MathError OpenRequirement := do
  let _ ← collateralScale decimals
  let preNum ← checkU256 (im * BPS)
  let required ← divCeil preNum CF_BPS
  let requiredWide ← atomsDebitCeilWide required prices.pLo decimals
  let atoms ← tryU64 requiredWide
  if atoms > freeAtoms then throw .insufficientFreeAtoms
  pure ⟨required, atoms⟩

end ColadaEngine
