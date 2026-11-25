/-
  The meaning of every `U256` operation of `math.rs`, on unbounded naturals.

  A `U256` is the number its four little-endian `u64` limbs spell. Every specification below
  takes and returns that number (`Nat`, always `< 2^256` for a real `U256`) and reports the
  same `MathError` as the Rust in the same situation. `ColadaEngine.Limbs` mirrors the Rust
  limb by limb; `ColadaEngine.Proofs.U256` proves the two agree on every input.
-/
import ColadaEngine.Spec.Basic

namespace ColadaEngine.Spec

/-- `math.rs:35` `U256::ZERO`: the wide amount zero (all four limbs `0`). -/
def ZERO : Nat := 0

/-- `math.rs:36` `U256::ONE`: the wide amount one (limbs `[1, 0, 0, 0]`). -/
def ONE : Nat := 1

/-- `math.rs:37` `U256::MAX`: the largest wide amount, `2^256 - 1` (all four limbs `u64::MAX`). -/
def MAX : Nat := U256_MAX

/-- `math.rs:39` `U256::from_u64`: a `u64` amount widened to 256 bits, value unchanged. -/
def fromU64 (v : Nat) : Nat := v

/-- `math.rs:43` `U256::from_u128`: a `u128` amount or price widened to 256 bits, value unchanged. -/
def fromU128 (v : Nat) : Nat := v

/-- `math.rs:47` `U256::from_limbs_le`: the number spelled by four little-endian `u64` limbs. -/
def fromLimbsLe (l0 l1 l2 l3 : Nat) : Nat :=
  l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2 + 2 ^ 192 * l3

/-- `math.rs:51` `U256::compare`: orders two wide amounts by value. -/
def compare (a b : Nat) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

/-- `math.rs:61` `U256::checked_add`: the sum of two wide amounts, refused when it does not fit
in 256 bits. -/
def checkedAdd (a b : Nat) : Except MathError Nat :=
  if a + b < 2 ^ 256 then .ok (a + b) else .error .u256Overflow

/-- `math.rs:75` `U256::checked_sub`: the difference of two wide amounts, refused when it would
be negative. -/
def checkedSub (a b : Nat) : Except MathError Nat :=
  if b ≤ a then .ok (a - b) else .error .u256Underflow

/-- `math.rs:95` `U256::checked_mul_u64`: a wide amount times a `u64` factor, refused when the
product does not fit in 256 bits. -/
def checkedMulU64 (a r : Nat) : Except MathError Nat :=
  if a * r < 2 ^ 256 then .ok (a * r) else .error .u256Overflow

/-- `math.rs:115` `U256::checked_shl_64`: a wide amount times `2^64`, refused when its top limb
is not zero (the shift would drop it). -/
def checkedShl64 (a : Nat) : Except MathError Nat :=
  if a < 2 ^ 192 then .ok (a * 2 ^ 64) else .error .u256Overflow

/-- `math.rs:109` `U256::checked_mul_u128`: a wide amount times a `u128` factor, computed as
`a·lo + (a·hi)·2^64` with three checked steps, each refused with `U256Overflow`. -/
def checkedMulU128 (a r : Nat) : Except MathError Nat := do
  let low ← checkedMulU64 a (r % 2 ^ 64)
  let high ← checkedMulU64 a (r / 2 ^ 64)
  let high ← checkedShl64 high
  checkedAdd low high

/-- `math.rs:122` `U256::bit`: bit `i` of a wide amount (`i < 256`; the Rust indexes out of
bounds, and panics, for a larger `i`). -/
def bit (a i : Nat) : Bool := a.testBit i

/-- `math.rs:126` `U256::div_rem_bounded`: quotient and remainder of a wide amount by a wide
divisor. A zero divisor is refused with `ZeroDenominator`; nothing else is ever refused
(the loop's `U256Overflow` exit is unreachable, see `Proofs.U256`). -/
def divRemBounded (n d : Nat) : Except MathError (Nat × Nat) :=
  if d = 0 then .error .zeroDenominator else .ok (n / d, n % d)

/-- `math.rs:175` `U256::div_ceil_bounded`: a wide amount divided by a wide divisor, rounded up:
the floor quotient, plus one (checked) when the remainder is not zero. -/
def divCeilBounded (n d : Nat) : Except MathError Nat := do
  let (q, r) ← divRemBounded n d
  if r = 0 then .ok q else checkedAdd q 1

/-- `math.rs:184` `U256::try_u64`: a wide amount narrowed to `u64`, refused with
`InvalidNarrowing` when it is `2^64` or more. -/
def tryU64 (a : Nat) : Except MathError Nat :=
  if a < 2 ^ 64 then .ok a else .error .invalidNarrowing

end ColadaEngine.Spec
