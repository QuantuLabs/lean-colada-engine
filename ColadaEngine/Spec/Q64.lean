/-
  The Q64.64 price multiplication of `math.rs`, on unbounded naturals.

  A price is a `u128` in Q64.64 fixed point (`2^64` means 1). Both functions multiply two such
  numbers into 256 bits and drop the low 64 bits, rounding down or up, then narrow back to `u128`.
-/
import ColadaEngine.Spec.U256

namespace ColadaEngine.Spec

/-- `math.rs:192` `mul_q64_floor`: the product of two Q64.64 values (prices, or a price and a
Q64.64 factor), rounded down; a zero operand is refused with `ZeroPrice`, a result of `2^128`
or more with `InvalidNarrowing`. `left` and `right` are Rust `u128`. -/
def mulQ64Floor (left right : Nat) : Except MathError Nat :=
  if left = 0 ∨ right = 0 then .error .zeroPrice
  else do
    let product ← checkedMulU128 (fromU128 left) right
    -- `U256([product.0[1], product.0[2], product.0[3], 0])`
    let value := product / 2 ^ 64
    -- `value.0[2] != 0 || value.0[3] != 0`
    if value ≥ 2 ^ 128 then .error .invalidNarrowing else .ok value

/-- `math.rs:204` `mul_q64_ceil`: the same product rounded up (one is added, checked, when any
of the dropped 64 bits is set); same refusals as `mulQ64Floor`. -/
def mulQ64Ceil (left right : Nat) : Except MathError Nat :=
  if left = 0 ∨ right = 0 then .error .zeroPrice
  else do
    let product ← checkedMulU128 (fromU128 left) right
    let value := product / 2 ^ 64
    -- `if product.0[0] != 0 { value.checked_add(U256::ONE)? }`
    let value ← if product % 2 ^ 64 ≠ 0 then checkedAdd value 1 else .ok value
    if value ≥ 2 ^ 128 then .error .invalidNarrowing else .ok value

end ColadaEngine.Spec
