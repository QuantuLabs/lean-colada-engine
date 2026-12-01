/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ConvertM

/-!
# Hand specifications of the two `convert` functions that `Spec/ConvertM.lean` does not state

Hand specifications of the two `convert` functions that `Spec/ConvertM.lean` does not state,
`compose_confidence_bps` (convert.rs:17) and `final_debit_partition` (convert.rs:208), at the
program candidate d8a4d29f. Integers, no extracted code.

A hand-written model: `Interface.ConvertCallers`, `Interface.ConvertWide` and
`Interface.QuoteCallers` state the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.ConvertWide
open ColadaEngineM ColadaEngineM.Convert

/-- `compose_confidence_bps` (convert.rs:17): the half-width of the band `[lower, upper]` around
    `point`, in bps of `point`, rounded up: `⌈max(point - lower, upper - point) · 10000 / point⌉`.
    Refused with `InvertedPriceBounds` unless `0 < lower ≤ point ≤ upper`, and with
    `OutOfEnvelope` when the value does not fit in 64 bits, then in 16 bits. -/
def composeConfidence (point lower upper : Nat) : Except MathError Nat := do
  if point = 0 ∨ lower = 0 ∨ lower > point ∨ point > upper then throw .invertedPriceBounds
  let deviation := max (point - lower) (upper - point)
  let num ← checkU256 (deviation * BPS)
  let bps ← divCeil num point
  if U64_MAX < bps then throw .outOfEnvelope
  if 65535 < bps then throw .outOfEnvelope
  pure bps

/-- `FinalDebitPartition` (convert.rs:76). -/
structure FinalDebitPartition where
  theoreticalDebitAtomsWide : Nat
  debitedAtoms : Nat
  coveredLossQuoteE6 : Nat
  uncoveredLossQuoteE6 : Nat
  deriving DecidableEq, Repr

/-- `final_debit_partition` (convert.rs:208): a loss of `loss` quote units is debited from at most
    `eligible` atoms at the low price. The theoretical debit is the loss converted at `p_lo` and
    rounded up. When it is at most `eligible`, it is debited and the loss is covered in full;
    otherwise `eligible` atoms are debited, they cover their quote value at `p_lo` (rounded down,
    capped at the loss), and the rest of the loss is uncovered. -/
def finalDebitPartition (loss : Nat) (prices : PriceBoundsQ64) (decimals eligible : Nat) :
    Except MathError FinalDebitPartition := do
  let _ ← collateralScale decimals
  let theo ← atomsDebitCeilWide loss prices.pLo decimals
  let fully := decide (theo ≤ eligible)
  let debited ← if fully then tryU64 theo else pure eligible
  let covered ← if fully then pure loss else do
    let q ← quoteE6FloorWide debited prices.pLo decimals
    pure (capQuoteWide q loss)
  if loss < covered then throw .u256Underflow
  pure ⟨theo, debited, covered, loss - covered⟩

end RealSpec.ConvertWide
