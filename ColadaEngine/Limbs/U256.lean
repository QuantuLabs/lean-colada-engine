/-
  A limb-for-limb mirror of `U256` in `math.rs`: four little-endian `UInt64` limbs, the same
  carries and borrows, the same division loop and the same early exits.

  Modelling choices (all value-preserving):
  * a Rust `u128` intermediate is a `Nat`; every one stays below `2^128`, so the Rust never wraps
    or panics on it (`Proofs.U256` checks each bound);
  * `x as u64` is `UInt64.ofNat x` (truncation mod `2^64`), `x >> 64` on a `u128` is `x >>> 64`;
  * the four-iteration `for` loops are unrolled, each iteration a call to the same step function;
  * `self.0[i]` is `get i`; the Rust panics for `i ≥ 4`, which no caller reaches (`bit` and the
    quotient update are only called with an index below 256).
-/
import ColadaEngine.Spec.Basic

namespace ColadaEngine.Limbs

/-- `struct U256([u64; 4])`, limb 0 least significant. -/
structure U256 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  deriving DecidableEq, Repr

namespace U256

/-- The number the limbs spell. -/
def toNat (x : U256) : Nat :=
  x.l0.toNat + 2 ^ 64 * x.l1.toNat + 2 ^ 128 * x.l2.toNat + 2 ^ 192 * x.l3.toNat

/-- `math.rs:35` `U256::ZERO`: `Self([0; 4])`. -/
def ZERO : U256 := ⟨0, 0, 0, 0⟩
/-- `math.rs:36` `U256::ONE`: `Self([1, 0, 0, 0])`. -/
def ONE : U256 := ⟨1, 0, 0, 0⟩
/-- `math.rs:37` `U256::MAX`: `Self([u64::MAX; 4])`. -/
def MAX : U256 := ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

/-- The limb constant `ZERO` that the division starts from and compares the divisor and the
remainder against is the amount 0. -/
theorem ZERO_toNat : ZERO.toNat = 0 := rfl

/-- The limb constant `ONE` that the ceiling division and the remainder update add is the
amount 1, so a rounded-up quotient is exactly one unit above the floor. -/
theorem ONE_toNat : ONE.toNat = 1 := rfl

/-- The limb constant `MAX`, which `secure_fill` (math.rs:597) falls back to when the division
fails, is the amount `2^256 - 1`, the largest a `U256` holds. -/
theorem MAX_toNat : MAX.toNat = U256_MAX := rfl

/-- `self.0[i]`. -/
def get (x : U256) : Nat → UInt64
  | 0 => x.l0
  | 1 => x.l1
  | 2 => x.l2
  | 3 => x.l3
  | _ => 0

/-- `self.0[i] = v`. -/
def set (x : U256) (i : Nat) (v : UInt64) : U256 :=
  match i with
  | 0 => { x with l0 := v }
  | 1 => { x with l1 := v }
  | 2 => { x with l2 := v }
  | 3 => { x with l3 := v }
  | _ => x

/-- `math.rs:39` `from_u64`. -/
def fromU64 (v : UInt64) : U256 := ⟨v, 0, 0, 0⟩

/-- `math.rs:43` `from_u128`: `[value as u64, (value >> 64) as u64, 0, 0]`. -/
def fromU128 (v : Nat) : U256 := ⟨UInt64.ofNat v, UInt64.ofNat (v >>> 64), 0, 0⟩

/-- `math.rs:47` `from_limbs_le`. -/
def fromLimbsLe (l0 l1 l2 l3 : UInt64) : U256 := ⟨l0, l1, l2, l3⟩

/-- One iteration of `compare`: `Equal` defers to the lower limbs, anything else returns. -/
def cmpStep (a b : UInt64) (lower : Ordering) : Ordering :=
  match Ord.compare a b with
  | .eq => lower
  | other => other

/-- `math.rs:51` `compare`: limbs 3, 2, 1, 0 in turn, first difference wins. -/
def compare (a b : U256) : Ordering :=
  cmpStep a.l3 b.l3 (cmpStep a.l2 b.l2 (cmpStep a.l1 b.l1 (cmpStep a.l0 b.l0 .eq)))

/-- One iteration of `checked_add`: `sum = a + b + carry` (u128), slot `sum as u64`,
carry `sum >> 64`. -/
def addStep (a b : UInt64) (carry : Nat) : UInt64 × Nat :=
  let sum := a.toNat + b.toNat + carry
  (UInt64.ofNat sum, sum >>> 64)

/-- `math.rs:61` `checked_add`. -/
def checkedAdd (x y : U256) : Except MathError U256 :=
  let s0 := addStep x.l0 y.l0 0
  let s1 := addStep x.l1 y.l1 s0.2
  let s2 := addStep x.l2 y.l2 s1.2
  let s3 := addStep x.l3 y.l3 s2.2
  if s3.2 != 0 then .error .u256Overflow else .ok ⟨s0.1, s1.1, s2.1, s3.1⟩

/-- One iteration of `checked_sub`: `right = b + borrow` (u128); slot `left - right` or
`2^64 + left - right`, borrow 0 or 1. -/
def subStep (a b : UInt64) (borrow : Nat) : UInt64 × Nat :=
  let left := a.toNat
  let right := b.toNat + borrow
  if left ≥ right then (UInt64.ofNat (left - right), 0)
  else (UInt64.ofNat (2 ^ 64 + left - right), 1)

/-- `math.rs:75` `checked_sub`. -/
def checkedSub (x y : U256) : Except MathError U256 :=
  let s0 := subStep x.l0 y.l0 0
  let s1 := subStep x.l1 y.l1 s0.2
  let s2 := subStep x.l2 y.l2 s1.2
  let s3 := subStep x.l3 y.l3 s2.2
  if s3.2 != 0 then .error .u256Underflow else .ok ⟨s0.1, s1.1, s2.1, s3.1⟩

/-- One iteration of `checked_mul_u64`: `product = a * rhs + carry` (u128). -/
def mulStep (a r : UInt64) (carry : Nat) : UInt64 × Nat :=
  let product := a.toNat * r.toNat + carry
  (UInt64.ofNat product, product >>> 64)

/-- `math.rs:95` `checked_mul_u64`. -/
def checkedMulU64 (x : U256) (r : UInt64) : Except MathError U256 :=
  let s0 := mulStep x.l0 r 0
  let s1 := mulStep x.l1 r s0.2
  let s2 := mulStep x.l2 r s1.2
  let s3 := mulStep x.l3 r s2.2
  if s3.2 != 0 then .error .u256Overflow else .ok ⟨s0.1, s1.1, s2.1, s3.1⟩

/-- `math.rs:115` `checked_shl_64`. -/
def checkedShl64 (x : U256) : Except MathError U256 :=
  if x.l3 != 0 then .error .u256Overflow else .ok ⟨0, x.l0, x.l1, x.l2⟩

/-- `math.rs:109` `checked_mul_u128`: `rhs as u64`, `(rhs >> 64) as u64`. -/
def checkedMulU128 (x : U256) (r : Nat) : Except MathError U256 := do
  let low ← checkedMulU64 x (UInt64.ofNat r)
  let high ← checkedMulU64 x (UInt64.ofNat (r >>> 64))
  let high ← checkedShl64 high
  checkedAdd low high

/-- `math.rs:122` `bit`: `((self.0[index / 64] >> (index % 64)) & 1) != 0`. -/
def bit (x : U256) (i : Nat) : Bool :=
  ((x.get (i / 64) >>> UInt64.ofNat (i % 64)) &&& 1) != 0

/-- `u64::leading_zeros`. -/
def leadingZeros (v : UInt64) : Nat :=
  if v = 0 then 64 else 63 - v.toNat.log2

/-- `self.0.iter().rposition(|limb| *limb != 0).map_or(0, |i| i * 64 + (64 - lz(self.0[i])))`. -/
def significantBits (x : U256) : Nat :=
  if x.l3 != 0 then 3 * 64 + (64 - leadingZeros x.l3)
  else if x.l2 != 0 then 2 * 64 + (64 - leadingZeros x.l2)
  else if x.l1 != 0 then 1 * 64 + (64 - leadingZeros x.l1)
  else if x.l0 != 0 then 0 * 64 + (64 - leadingZeros x.l0)
  else 0

/-- One iteration of the in-place left shift: `next = r >> 63`, `slot = (r << 1) | carry`. -/
def shlStep (r carry : UInt64) : UInt64 × UInt64 :=
  ((r <<< 1) ||| carry, r >>> 63)

/-- The `shifted` loop of `div_rem_bounded`: the remainder shifted left by one bit. -/
def shl1 (x : U256) : U256 :=
  let s0 := shlStep x.l0 0
  let s1 := shlStep x.l1 s0.2
  let s2 := shlStep x.l2 s1.2
  let s3 := shlStep x.l3 s2.2
  ⟨s0.1, s1.1, s2.1, s3.1⟩

/-- `quotient.0[bit / 64] |= 1_u64 << (bit % 64)`. -/
def orBit (q : U256) (i : Nat) : U256 :=
  q.set (i / 64) (q.get (i / 64) ||| ((1 : UInt64) <<< UInt64.ofNat (i % 64)))

/-- The body of `for bit in (0..significant_bits).rev()`; `divLoop n d k q r` runs the
iterations for bits `k-1, …, 0` in that order, from quotient `q` and remainder `r`. -/
def divLoop (n d : U256) : Nat → U256 → U256 → Except MathError (U256 × U256)
  | 0, q, r => .ok (q, r)
  | k + 1, q, r =>
    if r.l3 >>> 63 != 0 then .error .u256Overflow
    else
      let r := shl1 r
      match (if n.bit k then checkedAdd r ONE else .ok r) with
      | .error e => .error e
      | .ok r =>
        if compare r d != .lt then
          match checkedSub r d with
          | .error e => .error e
          | .ok r => divLoop n d k (orBit q k) r
        else divLoop n d k q r

/-- `math.rs:126` `div_rem_bounded`: zero check, the `u128` fast path, then the bit loop. -/
def divRemBounded (n d : U256) : Except MathError (U256 × U256) :=
  if d = ZERO then .error .zeroDenominator
  else if n.l2 = 0 ∧ n.l3 = 0 ∧ d.l2 = 0 ∧ d.l3 = 0 then
    let num := n.l0.toNat ||| (n.l1.toNat <<< 64)
    let den := d.l0.toNat ||| (d.l1.toNat <<< 64)
    .ok (fromU128 (num / den), fromU128 (num % den))
  else divLoop n d n.significantBits ZERO ZERO

/-- `math.rs:175` `div_ceil_bounded`. -/
def divCeilBounded (n d : U256) : Except MathError U256 := do
  let (q, r) ← divRemBounded n d
  if r = ZERO then .ok q else checkedAdd q ONE

/-- `math.rs:184` `try_u64`. -/
def tryU64 (x : U256) : Except MathError UInt64 :=
  if x.l1 != 0 || x.l2 != 0 || x.l3 != 0 then .error .invalidNarrowing else .ok x.l0

end U256

end ColadaEngine.Limbs

namespace ColadaEngine.Limbs

/-- `math.rs:192` `mul_q64_floor`, limb for limb (`left`, `right` are Rust `u128`). -/
def mulQ64Floor (left right : Nat) : Except MathError Nat :=
  if left = 0 ∨ right = 0 then .error .zeroPrice
  else do
    let product ← (U256.fromU128 left).checkedMulU128 right
    let value : U256 := ⟨product.l1, product.l2, product.l3, 0⟩
    if value.l2 != 0 || value.l3 != 0 then .error .invalidNarrowing
    else .ok (value.l0.toNat ||| (value.l1.toNat <<< 64))

/-- `math.rs:204` `mul_q64_ceil`, limb for limb. -/
def mulQ64Ceil (left right : Nat) : Except MathError Nat :=
  if left = 0 ∨ right = 0 then .error .zeroPrice
  else do
    let product ← (U256.fromU128 left).checkedMulU128 right
    let value : U256 := ⟨product.l1, product.l2, product.l3, 0⟩
    let value ← if product.l0 != 0 then value.checkedAdd U256.ONE else .ok value
    if value.l2 != 0 || value.l3 != 0 then .error .invalidNarrowing
    else .ok (value.l0.toNat ||| (value.l1.toNat <<< 64))

end ColadaEngine.Limbs
