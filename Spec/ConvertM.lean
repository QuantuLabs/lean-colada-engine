/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FundingM

/-!
# Conversions between quote amounts and collateral atoms (module copy)

Module copy of the hand specifications `ColadaEngine/Spec/Convert.lean` (the conversions between
quote amounts and collateral atoms) and `Spec/ConvertBasic.lean` (`compose_dispersion_bps`), for
the Lean `module` proofs: the same declarations word for word, in the namespaces `ColadaEngineM`
and `RealSpec.ConvertM`.

Rust source: `colada-engine/src/math.rs` at commit 5a45cbd for the conversions, as
`ColadaEngine.Spec.Convert` gives it; `programs/engine/src/convert.rs` at commit 8f7606dd for
`compose_dispersion_bps`, as `Spec.ConvertBasic` gives it.

A hand-written model: `Interface.Convert` and `Interface.ExpireExact` state the equality of the
extracted functions with it.
-/

@[expose] public section

namespace ColadaEngineM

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

end ColadaEngineM

namespace RealSpec.ConvertM

/-- `compose_dispersion_bps`: two dispersions `l` and `r` in bps composed as
    `l + r + ⌈l · r / 10000⌉`, refused with `OutOfEnvelope` above 10000 bps. -/
def composeDispersion (l r : Nat) : Except ColadaEngineM.MathError Nat :=
  if 10000 < l + r + (l * r + 9999) / 10000 then .error .outOfEnvelope
  else .ok (l + r + (l * r + 9999) / 10000)

/-- The composition does not depend on the order of its arguments. -/
theorem composeDispersion_comm (l r : Nat) : composeDispersion l r = composeDispersion r l := by
  unfold composeDispersion
  rw [Nat.add_comm l r, Nat.mul_comm l r]

/-- An accepted composition is at least the sum of the two dispersions and at most 10000 bps. -/
theorem composeDispersion_ok {l r v : Nat} (h : composeDispersion l r = .ok v) :
    l + r ≤ v ∧ v ≤ 10000 := by
  unfold composeDispersion at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    subst h
    omega

/-- Composing with a zero dispersion returns the other one. -/
theorem composeDispersion_zero (r : Nat) (h : r ≤ 10000) : composeDispersion 0 r = .ok r := by
  unfold composeDispersion
  have e : 0 + r + (0 * r + 9999) / 10000 = r := by omega
  rw [e, if_neg (by omega)]

end RealSpec.ConvertM
