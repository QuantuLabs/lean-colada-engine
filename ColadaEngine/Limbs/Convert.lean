/-
  The conversions of `math.rs:286-458` written call for call on the limb mirror `Limbs.U256`:
  the same `U256` operations as the Rust, in the same order, with the same early returns.
  Rust types: `u8` is `UInt8`, `u64` is `UInt64`, `U256` is `Limbs.U256`; a Rust `u128` (a
  Q64.64 price) is a `Nat` below `2 ^ 128`, as in `Limbs.U256.fromU128`.
  `ColadaEngine.Proofs.ConvertRefines` proves each one equal to its `Nat` specification.
-/
import ColadaEngine.Limbs.U256
import ColadaEngine.Spec.Partition

namespace ColadaEngine.Limbs

open U256

/-- `QUOTE_E6_SCALE` as a `u64`. -/
def E6u : UInt64 := 1000000
/-- `COLLATERAL_FACTOR_BPS` as a `u64`. -/
def CFu : UInt64 := 5000
/-- `BPS_DENOMINATOR` as a `u64`. -/
def BPSu : UInt64 := 10000

/-- `OpenRequirement` (math.rs:273) with its Rust field types. -/
structure OpenRequirement where
  requiredPreHaircutQuoteE6Wide : U256
  requiredAllocationAtoms : UInt64

/-- The numbers an `OpenRequirement` holds. -/
def OpenRequirement.toSpec (o : OpenRequirement) : ColadaEngine.OpenRequirement :=
  ⟨o.requiredPreHaircutQuoteE6Wide.toNat, o.requiredAllocationAtoms.toNat⟩

/-- `FinalDebitPartition` (math.rs:279) with its Rust field types. -/
structure FinalDebitPartition where
  theoreticalDebitAtomsWide : U256
  debitedAtoms : UInt64
  coveredLossQuoteE6 : UInt64
  uncoveredLossQuoteE6 : UInt64

/-- The numbers a `FinalDebitPartition` holds. -/
def FinalDebitPartition.toSpec (f : FinalDebitPartition) : ColadaEngine.FinalDebitPartition :=
  ⟨f.theoreticalDebitAtomsWide.toNat, f.debitedAtoms.toNat, f.coveredLossQuoteE6.toNat,
    f.uncoveredLossQuoteE6.toNat⟩

/-- `math.rs:287` `collateral_scale`: atoms per whole token, 6 to 9 decimals only. -/
def collateralScale (d : UInt8) : Except MathError UInt64 :=
  if d = 6 then .ok 1000000
  else if d = 7 then .ok 10000000
  else if d = 8 then .ok 100000000
  else if d = 9 then .ok 1000000000
  else .error .invalidDecimals

/-- `math.rs:310` `quote_e6_floor_wide`: quote value of `atoms` at `price`, rounded down. -/
def quoteE6FloorWide (atoms : UInt64) (price : Nat) (d : UInt8) : Except MathError U256 := do
  let scale ← collateralScale d
  if price = 0 then throw .zeroPrice
  let n1 ← (fromU64 atoms).checkedMulU128 price
  let numerator ← n1.checkedMulU64 E6u
  let denominator ← (fromU64 scale).checkedShl64
  let p ← numerator.divRemBounded denominator
  pure p.1

/-- The `map_err` of `atom_ratio_wide`: `U256Overflow` becomes `OutOfEnvelope`. -/
def envelope : Except MathError U256 → Except MathError U256
  | .error .u256Overflow => .error .outOfEnvelope
  | r => r

/-- `math.rs:326` `atom_ratio_wide`: numerator and denominator of `quote` in atoms at `price`. -/
def atomRatioWide (quote : U256) (price : Nat) (d : UInt8) : Except MathError (U256 × U256) := do
  let scale ← collateralScale d
  if price = 0 then throw .zeroPrice
  let numerator ← envelope ((quote.checkedMulU64 scale).bind checkedShl64)
  let denominator ← (fromU128 price).checkedMulU64 E6u
  pure (numerator, denominator)

/-- `math.rs:346` `atoms_debit_ceil_wide`: atoms charged for `quote`, rounded up. -/
def atomsDebitCeilWide (quote : U256) (price : Nat) (d : UInt8) : Except MathError U256 := do
  let (numerator, denominator) ← atomRatioWide quote price d
  numerator.divCeilBounded denominator

/-- `math.rs:355` `atoms_payout_floor_wide`: atoms paid for `quote`, rounded down. -/
def atomsPayoutFloorWide (quote : U256) (price : Nat) (d : UInt8) : Except MathError U256 := do
  let (numerator, denominator) ← atomRatioWide quote price d
  let p ← numerator.divRemBounded denominator
  pure p.1

/-- `math.rs:364` `credited_quote_e6_wide`: margin credit of `atoms` at `p_lo` after the 50 %
collateral factor. -/
def creditedQuoteE6Wide (atoms : UInt64) (pLo : Nat) (d : UInt8) : Except MathError U256 := do
  let raw ← quoteE6FloorWide atoms pLo d
  let numerator ← raw.checkedMulU64 CFu
  let p ← numerator.divRemBounded (fromU64 BPSu)
  pure p.1

/-- `math.rs:376` `cap_quote_wide`: a wide quote value capped by a `u64` cap; below the cap,
the low limb. -/
def capQuoteWide (value : U256) (cap : UInt64) : UInt64 :=
  if U256.compare value (fromU64 cap) == .gt then cap else value.l0

/-- `math.rs:387` `open_pre_haircut_requirement`: the pre-haircut quote and the atoms needed
to open with initial margin `im`, refused beyond `freeAtoms`. -/
def openPreHaircutRequirement (im : UInt64) (prices : PriceBoundsQ64) (d : UInt8)
    (freeAtoms : UInt64) : Except MathError OpenRequirement := do
  let _ ← collateralScale d
  let preNum ← (fromU64 im).checkedMulU64 BPSu
  let required ← preNum.divCeilBounded (fromU64 CFu)
  let requiredWide ← atomsDebitCeilWide required prices.pLo d
  let atoms ← requiredWide.tryU64
  if atoms > freeAtoms then throw .insufficientFreeAtoms
  pure ⟨required, atoms⟩

/-- `math.rs:412` `final_debit_partition`: split a loss into the part `eligible` atoms at
`p_lo` cover and the uncovered rest. -/
def finalDebitPartition (loss : UInt64) (prices : PriceBoundsQ64) (d : UInt8)
    (eligible : UInt64) : Except MathError FinalDebitPartition := do
  let _ ← collateralScale d
  let theoretical ← atomsDebitCeilWide (fromU64 loss) prices.pLo d
  let eligibleWide := fromU64 eligible
  let fullyCovered := U256.compare theoretical eligibleWide != .gt
  let debited ← if fullyCovered then theoretical.tryU64 else pure eligible
  let covered ← if fullyCovered then pure loss else do
    let value ← quoteE6FloorWide debited prices.pLo d
    pure (capQuoteWide value loss)
  let uncovered ← if covered ≤ loss then pure (loss - covered) else throw .u256Underflow
  pure ⟨theoretical, debited, covered, uncovered⟩

/-- `math.rs:450` `displayed_subatom_impairment_bound_quote_e6`: one atom's quote value at
`p_hi`, rounded up. -/
def displayedSubatomImpairmentBoundQuoteE6 (prices : PriceBoundsQ64) (d : UInt8) :
    Except MathError U256 := do
  let scale ← collateralScale d
  let numerator ← (fromU128 prices.pHi).checkedMulU64 E6u
  let denominator ← (fromU64 scale).checkedShl64
  numerator.divCeilBounded denominator

end ColadaEngine.Limbs
