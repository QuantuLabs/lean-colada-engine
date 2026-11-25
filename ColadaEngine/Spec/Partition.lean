/-
  The split of a final loss into the part the user's collateral covers and the part it does
  not, and the display bound for sub-atom rounding.
  Rust source: colada-engine/src/math.rs:412-458 (commit 5a45cbd).
  Same conventions as `ColadaEngine/Spec/Convert.lean`.
-/
import ColadaEngine.Spec.Convert

namespace ColadaEngine

open Convert

/-- `FinalDebitPartition` (math.rs:279). -/
structure FinalDebitPartition where
  theoreticalDebitAtomsWide : Nat
  debitedAtoms : Nat
  coveredLossQuoteE6 : Nat
  uncoveredLossQuoteE6 : Nat
  deriving DecidableEq, Repr

/-- `final_debit_partition` (math.rs:412): charge a loss of `loss` quote against at most
    `eligible` atoms valued at `p_lo`. If the atoms needed (rounded up) fit, they are all
    debited and the whole loss is covered; otherwise every eligible atom is debited, the
    covered part is their value (rounded down, capped by the loss) and the rest is
    uncovered. -/
def finalDebitPartition (loss : Nat) (prices : PriceBoundsQ64) (decimals eligible : Nat) :
    Except MathError FinalDebitPartition := do
  let _ ← collateralScale decimals
  let theoretical ← atomsDebitCeilWide loss prices.pLo decimals
  let fullyCovered := decide (theoretical ≤ eligible)
  let debited ← if fullyCovered then tryU64 theoretical else pure eligible
  let covered ← if fullyCovered then pure loss else do
    let value ← quoteE6FloorWide debited prices.pLo decimals
    pure (capQuoteWide value loss)
  let uncovered ← if covered ≤ loss then pure (loss - covered) else throw .u256Underflow
  pure ⟨theoretical, debited, covered, uncovered⟩

/-- `displayed_subatom_impairment_bound_quote_e6` (math.rs:450): the quote value of one atom
    at the high price, rounded up: `ceil(p_hi * 10^6 / (scale * 2^64))`. -/
def displayedSubatomImpairmentBoundQuoteE6 (prices : PriceBoundsQ64) (decimals : Nat) :
    Except MathError Nat := do
  let scale ← collateralScale decimals
  let numerator ← checkU256 (prices.pHi * E6)
  let denominator ← shl64 scale
  divCeil numerator denominator

end ColadaEngine
