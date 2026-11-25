/-
  Composition of price uncertainties: `compose_confidence_bps` and `compose_dispersion_bps`.
  Rust source: colada-engine/src/math.rs:221-256 (commit 5a45cbd).

  Both functions take Rust integers (`u128`, `u16`) and use the `U256` helpers of
  `Spec/U256.lean` at their exact meaning (`checked_mul_u64`, `div_ceil_bounded`, `try_u64`).
  Every `checked_*` the Rust performs is mirrored, in the same order, with the same error,
  including the branches the proofs show unreachable.
-/
import ColadaEngine.Spec.U256

namespace ColadaEngine.Compose

open ColadaEngine.Spec

/-- `u16::try_from(u64)` mapped to `OutOfEnvelope`: a bps value must fit in 16 bits. -/
def toU16 (v : Nat) : Except MathError Nat :=
  if v < 2 ^ 16 then .ok v else .error .outOfEnvelope

/-- `u128::checked_sub(..).ok_or(U256Underflow)`. -/
def subU128 (a b : Nat) : Except MathError Nat :=
  if b ≤ a then .ok (a - b) else .error .u256Underflow

/-- `math.rs:221` `compose_confidence_bps`: the half-width of the price band
    `[lower, upper]` around `point`, in basis points of `point`, rounded up: the smallest
    whole bps `b` such that `point ± b/10000 · point` contains both bounds.
    A zero `point` or `lower`, or a band that does not contain `point`, is refused with
    `InvertedPriceBounds`; a width of `2^64` bps or more with `InvalidNarrowing`
    (`try_u64`); a width of `2^16` bps or more with `OutOfEnvelope` (`u16::try_from`).
    Inputs are `u128` (`< 2^128`). -/
def composeConfidenceBps (point lower upper : Nat) : Except MathError Nat := do
  if point = 0 ∨ lower = 0 ∨ lower > point ∨ point > upper then
    throw .invertedPriceBounds
  let down ← subU128 point lower
  let up ← subU128 upper point
  let deviation := max down up
  let scaled ← checkedMulU64 (fromU128 deviation) BPS
  let q ← divCeilBounded scaled (fromU128 point)
  let bps ← Spec.tryU64 q
  toU16 bps

/-- `u64::checked_mul` / `u64::checked_add` mapped to `U256Overflow`. -/
def checkedU64 (v : Nat) : Except MathError Nat :=
  if v < 2 ^ 64 then .ok v else .error .u256Overflow

/-- `math.rs:240` `compose_dispersion_bps`: two relative widths (bps) stacked
    multiplicatively, rounded up: `left + right + ceil(left · right / 10000)`, i.e. the
    width of `(1 + left)(1 + right) - 1`. Refused with `OutOfEnvelope` above 10000 bps
    (100 %). Inputs are `u16` (`< 2^16`); the `U256Overflow` exits of the `u64`
    arithmetic are mirrored but never taken. -/
def composeDispersionBps (left right : Nat) : Except MathError Nat := do
  let prod ← checkedU64 (left * right)
  let rounded ← checkedU64 (prod + (BPS - 1))
  let cross := rounded / BPS
  let sum ← checkedU64 (left + right)
  let value ← checkedU64 (sum + cross)
  if value > BPS then throw .outOfEnvelope
  pure value

end ColadaEngine.Compose
