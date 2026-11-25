import ColadaEngine.Percolator.I128

/-!
# `percolator/src/i128.rs`: the two Rust representations, bit for bit

* `#[cfg(not(kani))]` (what is deployed): `I128([u64; 2])` and `U128([u64; 2])`, `[lo, hi]`.
  Modelled as `I128Bpf` / `U128Bpf`, two `UInt64` fields. Every method goes through `get`
  (reassemble the halves), calls the primitive `i128` / `u128` method, then `new` (split).
* `#[cfg(kani)]`: `I128(i128)` and `U128(u128)` transparent newtypes. Modelled as `I128Kani` /
  `U128Kani` around a `BitVec 128`.

A Rust primitive `i128` / `u128` value is a `BitVec 128` (`toInt` / `toNat` read it). The
primitive methods the wrappers call are in `Prim`, written as `core::num` implements or
documents them (e.g. `saturating_mul` is `checked_mul`, then `MAX` if both signs agree else
`MIN`), so that `Proofs/I128.lean` shows these case splits really are the clamp of `I128.lean`.
-/
namespace ColadaEngine.Percolator

/-! ## The primitive `i128` / `u128` methods the wrappers call (`core::num`) -/
namespace Prim

/-- `i128::MIN`. -/
def i128Min : BitVec 128 := BitVec.intMin 128
/-- `i128::MAX`. -/
def i128Max : BitVec 128 := BitVec.intMax 128
/-- `u128::MAX`. -/
def u128Max : BitVec 128 := BitVec.allOnes 128

/-- `x < 0` on an `i128`. -/
def i128IsNeg (x : BitVec 128) : Bool := decide (x.toInt < 0)

/-- `i128::checked_add`: `None` exactly when `overflowing_add` reports overflow. -/
def i128CheckedAdd (a b : BitVec 128) : Option (BitVec 128) :=
  if a.saddOverflow b then none else some (a + b)

/-- `i128::checked_sub`. -/
def i128CheckedSub (a b : BitVec 128) : Option (BitVec 128) :=
  if a.ssubOverflow b then none else some (a - b)

/-- `i128::checked_mul`. -/
def i128CheckedMul (a b : BitVec 128) : Option (BitVec 128) :=
  if a.smulOverflow b then none else some (a * b)

/-- `i128::checked_div`: `if rhs == 0 || (self == MIN && rhs == -1) { None } else
{ Some(self / rhs) }`; `/` on `i128` rounds toward zero (`BitVec.sdiv`). -/
def i128CheckedDiv (a b : BitVec 128) : Option (BitVec 128) :=
  if b == 0 || (a == i128Min && b == -1) then none else some (a.sdiv b)

/-- `i128::saturating_add` (a compiler intrinsic in `core`), as its documented case split:
`match checked_add { Some(x) => x, None if rhs < 0 => MIN, None => MAX }`. -/
def i128SaturatingAdd (a b : BitVec 128) : BitVec 128 :=
  match i128CheckedAdd a b with
  | some x => x
  | none => if i128IsNeg b then i128Min else i128Max

/-- `i128::saturating_sub` (a compiler intrinsic in `core`), as its documented case split:
`match checked_sub { Some(x) => x, None if rhs > 0 => MIN, None => MAX }`. -/
def i128SaturatingSub (a b : BitVec 128) : BitVec 128 :=
  match i128CheckedSub a b with
  | some x => x
  | none => if decide (0 < b.toInt) then i128Min else i128Max

/-- `i128::saturating_mul`: `match checked_mul { Some(x) => x,
None if (self < 0) == (rhs < 0) => MAX, None => MIN }`. -/
def i128SaturatingMul (a b : BitVec 128) : BitVec 128 :=
  match i128CheckedMul a b with
  | some x => x
  | none => if i128IsNeg a == i128IsNeg b then i128Max else i128Min

/-- `i128::saturating_neg`: `saturating_sub(0, self)`. -/
def i128SaturatingNeg (a : BitVec 128) : BitVec 128 := i128SaturatingSub 0 a

/-- `i128::saturating_abs`: `if self.is_negative() { self.saturating_neg() } else { self }`. -/
def i128SaturatingAbs (a : BitVec 128) : BitVec 128 :=
  if i128IsNeg a then i128SaturatingNeg a else a

/-- `i128::unsigned_abs`: `self.wrapping_abs() as u128`, `wrapping_abs` negating modulo
`2^128` when negative. -/
def i128UnsignedAbs (a : BitVec 128) : BitVec 128 := if i128IsNeg a then -a else a

/-- `i128::wrapping_add`. -/
def i128WrappingAdd (a b : BitVec 128) : BitVec 128 := a + b

/-- `Ord::cmp` on `i128`. -/
def i128Cmp (a b : BitVec 128) : Ordering :=
  if a.slt b then .lt else if a == b then .eq else .gt

/-- `val as i128` for `val : i64`: sign extension. -/
def i64AsI128 (v : BitVec 64) : BitVec 128 := v.signExtend 128

/-- `u128::checked_add`. -/
def u128CheckedAdd (a b : BitVec 128) : Option (BitVec 128) :=
  if a.uaddOverflow b then none else some (a + b)

/-- `u128::checked_sub`: `if self < rhs { None } else { Some(self - rhs) }`. -/
def u128CheckedSub (a b : BitVec 128) : Option (BitVec 128) :=
  if a.usubOverflow b then none else some (a - b)

/-- `u128::checked_mul`. -/
def u128CheckedMul (a b : BitVec 128) : Option (BitVec 128) :=
  if a.umulOverflow b then none else some (a * b)

/-- `u128::checked_div`: `None` when `rhs == 0`. -/
def u128CheckedDiv (a b : BitVec 128) : Option (BitVec 128) :=
  if b == 0 then none else some (a / b)

/-- `u128::saturating_add`: `checked_add` else `MAX`. -/
def u128SaturatingAdd (a b : BitVec 128) : BitVec 128 := (u128CheckedAdd a b).getD u128Max

/-- `u128::saturating_sub`: `checked_sub` else `0`. -/
def u128SaturatingSub (a b : BitVec 128) : BitVec 128 := (u128CheckedSub a b).getD 0

/-- `u128::saturating_mul`: `checked_mul` else `MAX`. -/
def u128SaturatingMul (a b : BitVec 128) : BitVec 128 := (u128CheckedMul a b).getD u128Max

/-- `u128::wrapping_add`. -/
def u128WrappingAdd (a b : BitVec 128) : BitVec 128 := a + b

/-- `self / rhs` on `u128`: panics `attempt to divide by zero` when `rhs == 0`. -/
def u128Div (a b : BitVec 128) : Except RustPanic (BitVec 128) :=
  if b == 0 then .error .divideByZero else .ok (a / b)

/-- `Ord::cmp` on `u128`. -/
def u128Cmp (a b : BitVec 128) : Ordering :=
  if a.ult b then .lt else if a == b then .eq else .gt

/-- `val as u128` for `val : u64`: zero extension. -/
def u64AsU128 (v : BitVec 64) : BitVec 128 := v.setWidth 128

/-- `x as u64` for `x : i128` or `u128`: keep the low 64 bits. -/
def asU64 (x : BitVec 128) : UInt64 := UInt64.ofBitVec (x.setWidth 64)

/-- `x as i128` / `x as u128` for `x : u64`: zero extension. -/
def u64As128 (x : UInt64) : BitVec 128 := x.toBitVec.setWidth 128

end Prim

/-! ## `#[cfg(not(kani))] pub struct I128([u64; 2])` (`i128.rs:239`) -/

/-- The deployed signed wrapper: `self.0[0]` is `lo`, `self.0[1]` is `hi`. The derived
`PartialEq` compares the two halves, which is what `DecidableEq` does here. -/
structure I128Bpf where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr

namespace I128Bpf
open Prim

/-- `ZERO` (`i128.rs:243`). -/
def ZERO : I128Bpf := ⟨0, 0⟩
/-- `MIN` (`i128.rs:244`): `[0, 0x8000_0000_0000_0000]`. -/
def MIN : I128Bpf := ⟨0, 0x8000000000000000⟩
/-- `MAX` (`i128.rs:245`): `[u64::MAX, 0x7FFF_FFFF_FFFF_FFFF]`. -/
def MAX : I128Bpf := ⟨0xFFFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF⟩

/-- `new` (`i128.rs:248`): `[val as u64, (val >> 64) as u64]`; `>>` on `i128` is arithmetic. -/
def new (val : BitVec 128) : I128Bpf := ⟨asU64 val, asU64 (val.sshiftRight 64)⟩

/-- `get` (`i128.rs:253`): `((self.0[1] as i128) << 64) | (self.0[0] as u128 as i128)`.
`self.0[1] as i128` ZERO-extends the `u64` (despite the "sign-extend" comment); the shift
pushes the extension out, leaving `hi` in bits 64..127. -/
def get (self : I128Bpf) : BitVec 128 := (u64As128 self.hi <<< 64) ||| u64As128 self.lo

/-- `set` (`i128.rs:259`): writes `val as u64` then `(val >> 64) as u64`; the new state. -/
def set (self : I128Bpf) (val : BitVec 128) : I128Bpf :=
  let s := { self with lo := asU64 val }
  { s with hi := asU64 (val.sshiftRight 64) }

/-- `checked_add` (`i128.rs:265`). -/
def checkedAdd (self : I128Bpf) (rhs : BitVec 128) : Option I128Bpf :=
  (i128CheckedAdd self.get rhs).map new
/-- `checked_sub` (`i128.rs:270`). -/
def checkedSub (self : I128Bpf) (rhs : BitVec 128) : Option I128Bpf :=
  (i128CheckedSub self.get rhs).map new
/-- `checked_mul` (`i128.rs:275`). -/
def checkedMul (self : I128Bpf) (rhs : BitVec 128) : Option I128Bpf :=
  (i128CheckedMul self.get rhs).map new
/-- `checked_div` (`i128.rs:280`). -/
def checkedDiv (self : I128Bpf) (rhs : BitVec 128) : Option I128Bpf :=
  (i128CheckedDiv self.get rhs).map new
/-- `saturating_add` (`i128.rs:285`). -/
def saturatingAdd (self : I128Bpf) (rhs : BitVec 128) : I128Bpf :=
  new (i128SaturatingAdd self.get rhs)
/-- `saturating_add_i128` (`i128.rs:290`). -/
def saturatingAddI128 (self rhs : I128Bpf) : I128Bpf := new (i128SaturatingAdd self.get rhs.get)
/-- `saturating_sub` (`i128.rs:295`). -/
def saturatingSub (self : I128Bpf) (rhs : BitVec 128) : I128Bpf :=
  new (i128SaturatingSub self.get rhs)
/-- `saturating_sub_i128` (`i128.rs:300`). -/
def saturatingSubI128 (self rhs : I128Bpf) : I128Bpf := new (i128SaturatingSub self.get rhs.get)
/-- `wrapping_add` (`i128.rs:305`). -/
def wrappingAdd (self : I128Bpf) (rhs : BitVec 128) : I128Bpf := new (i128WrappingAdd self.get rhs)
/-- `abs` (`i128.rs:310`): `saturating_abs`. -/
def abs (self : I128Bpf) : I128Bpf := new (i128SaturatingAbs self.get)
/-- `unsigned_abs` (`i128.rs:315`): returns a primitive `u128`. -/
def unsignedAbs (self : I128Bpf) : BitVec 128 := i128UnsignedAbs self.get
/-- `is_zero` (`i128.rs:320`): `self.0[0] == 0 && self.0[1] == 0`. -/
def isZero (self : I128Bpf) : Bool := self.lo == 0 && self.hi == 0
/-- `is_negative` (`i128.rs:325`): `(self.0[1] as i64) < 0`. -/
def isNegative (self : I128Bpf) : Bool := decide (self.hi.toBitVec.toInt < 0)
/-- `is_positive` (`i128.rs:330`): `!self.is_zero() && !self.is_negative()`. -/
def isPositive (self : I128Bpf) : Bool := !self.isZero && !self.isNegative
/-- `Default` (`i128.rs:337`). -/
def default : I128Bpf := ZERO
/-- `Debug` (`i128.rs:344`): `I128({self.get()})`. -/
def debugFmt (self : I128Bpf) : String := "I128(" ++ toString self.get.toInt ++ ")"
/-- `Display` (`i128.rs:351`). -/
def displayFmt (self : I128Bpf) : String := toString self.get.toInt
/-- `From<i128>` (`i128.rs:358`). -/
def fromI128 (val : BitVec 128) : I128Bpf := new val
/-- `From<i64>` (`i128.rs:365`): `Self::new(val as i128)`. -/
def fromI64 (val : BitVec 64) : I128Bpf := new (i64AsI128 val)
/-- `From<I128> for i128` (`i128.rs:372`). -/
def intoI128 (self : I128Bpf) : BitVec 128 := self.get
/-- `Ord` (`i128.rs:386`): `self.get().cmp(&other.get())`. -/
def cmp (self other : I128Bpf) : Ordering := i128Cmp self.get other.get
/-- `PartialOrd` (`i128.rs:379`). -/
def partialCmp (self other : I128Bpf) : Option Ordering := some (cmp self other)
/-- Derived `PartialEq` (`i128.rs:238`): field by field. -/
def eq (self other : I128Bpf) : Bool := self.lo == other.lo && self.hi == other.hi
/-- `Add<i128>` (`i128.rs:871`). -/
def add (self : I128Bpf) (rhs : BitVec 128) : I128Bpf := new (i128SaturatingAdd self.get rhs)
/-- `Add<I128>` (`i128.rs:879`). -/
def addI128 (self rhs : I128Bpf) : I128Bpf := new (i128SaturatingAdd self.get rhs.get)
/-- `Sub<i128>` (`i128.rs:887`). -/
def sub (self : I128Bpf) (rhs : BitVec 128) : I128Bpf := new (i128SaturatingSub self.get rhs)
/-- `Sub<I128>` (`i128.rs:895`). -/
def subI128 (self rhs : I128Bpf) : I128Bpf := new (i128SaturatingSub self.get rhs.get)
/-- `Mul<i128>` (`i128.rs:903`; no Kani counterpart). -/
def mul (self : I128Bpf) (rhs : BitVec 128) : I128Bpf := new (i128SaturatingMul self.get rhs)
/-- `Neg` (`i128.rs:911`). -/
def neg (self : I128Bpf) : I128Bpf := new (i128SaturatingNeg self.get)
/-- `AddAssign<i128>` (`i128.rs:918`): `*self = *self + rhs`. -/
def addAssign (self : I128Bpf) (rhs : BitVec 128) : I128Bpf := add self rhs
/-- `SubAssign<i128>` (`i128.rs:925`): `*self = *self - rhs`. -/
def subAssign (self : I128Bpf) (rhs : BitVec 128) : I128Bpf := sub self rhs

/-- The signed amount the two halves hold (abstraction function, not Rust code). -/
def toInt (self : I128Bpf) : Int := self.get.toInt

end I128Bpf

/-! ## `#[cfg(not(kani))] pub struct U128([u64; 2])` (`i128.rs:635`) -/

/-- The deployed unsigned wrapper: `self.0[0]` is `lo`, `self.0[1]` is `hi`. -/
structure U128Bpf where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr

namespace U128Bpf
open Prim

/-- `ZERO` (`i128.rs:639`). -/
def ZERO : U128Bpf := ⟨0, 0⟩
/-- `MAX` (`i128.rs:640`): `[u64::MAX, u64::MAX]`. -/
def MAX : U128Bpf := ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩
/-- `new` (`i128.rs:643`): `[val as u64, (val >> 64) as u64]`; `>>` on `u128` is logical. -/
def new (val : BitVec 128) : U128Bpf := ⟨asU64 val, asU64 (val >>> 64)⟩
/-- `get` (`i128.rs:648`): `((self.0[1] as u128) << 64) | (self.0[0] as u128)`. -/
def get (self : U128Bpf) : BitVec 128 := (u64As128 self.hi <<< 64) ||| u64As128 self.lo
/-- `set` (`i128.rs:653`): the new state. -/
def set (self : U128Bpf) (val : BitVec 128) : U128Bpf :=
  let s := { self with lo := asU64 val }
  { s with hi := asU64 (val >>> 64) }
/-- `checked_add` (`i128.rs:659`). -/
def checkedAdd (self : U128Bpf) (rhs : BitVec 128) : Option U128Bpf :=
  (u128CheckedAdd self.get rhs).map new
/-- `checked_sub` (`i128.rs:664`). -/
def checkedSub (self : U128Bpf) (rhs : BitVec 128) : Option U128Bpf :=
  (u128CheckedSub self.get rhs).map new
/-- `checked_mul` (`i128.rs:669`). -/
def checkedMul (self : U128Bpf) (rhs : BitVec 128) : Option U128Bpf :=
  (u128CheckedMul self.get rhs).map new
/-- `checked_div` (`i128.rs:674`). -/
def checkedDiv (self : U128Bpf) (rhs : BitVec 128) : Option U128Bpf :=
  (u128CheckedDiv self.get rhs).map new
/-- `saturating_add` (`i128.rs:679`). -/
def saturatingAdd (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := new (u128SaturatingAdd self.get rhs)
/-- `saturating_add_u128` (`i128.rs:684`). -/
def saturatingAddU128 (self rhs : U128Bpf) : U128Bpf := new (u128SaturatingAdd self.get rhs.get)
/-- `saturating_sub` (`i128.rs:689`). -/
def saturatingSub (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := new (u128SaturatingSub self.get rhs)
/-- `saturating_sub_u128` (`i128.rs:694`). -/
def saturatingSubU128 (self rhs : U128Bpf) : U128Bpf := new (u128SaturatingSub self.get rhs.get)
/-- `saturating_mul` (`i128.rs:699`). -/
def saturatingMul (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := new (u128SaturatingMul self.get rhs)
/-- `wrapping_add` (`i128.rs:704`). -/
def wrappingAdd (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := new (u128WrappingAdd self.get rhs)
/-- `max` (`i128.rs:709`): `if self.get() >= rhs.get() { self } else { rhs }`. -/
def max (self rhs : U128Bpf) : U128Bpf := if rhs.get.ule self.get then self else rhs
/-- `min` (`i128.rs:718`): `if self.get() <= rhs.get() { self } else { rhs }`. -/
def min (self rhs : U128Bpf) : U128Bpf := if self.get.ule rhs.get then self else rhs
/-- `is_zero` (`i128.rs:727`): `self.0[0] == 0 && self.0[1] == 0`. -/
def isZero (self : U128Bpf) : Bool := self.lo == 0 && self.hi == 0
/-- `Default` (`i128.rs:734`). -/
def default : U128Bpf := ZERO
/-- `Debug` (`i128.rs:741`). -/
def debugFmt (self : U128Bpf) : String := "U128(" ++ toString self.get.toNat ++ ")"
/-- `Display` (`i128.rs:748`). -/
def displayFmt (self : U128Bpf) : String := toString self.get.toNat
/-- `From<u128>` (`i128.rs:755`). -/
def fromU128 (val : BitVec 128) : U128Bpf := new val
/-- `From<u64>` (`i128.rs:762`): `Self::new(val as u128)`. -/
def fromU64 (val : BitVec 64) : U128Bpf := new (u64AsU128 val)
/-- `From<U128> for u128` (`i128.rs:769`). -/
def intoU128 (self : U128Bpf) : BitVec 128 := self.get
/-- `Ord` (`i128.rs:783`). -/
def cmp (self other : U128Bpf) : Ordering := u128Cmp self.get other.get
/-- `PartialOrd` (`i128.rs:776`). -/
def partialCmp (self other : U128Bpf) : Option Ordering := some (cmp self other)
/-- Derived `PartialEq` (`i128.rs:634`): field by field. -/
def eq (self other : U128Bpf) : Bool := self.lo == other.lo && self.hi == other.hi
/-- `Add<u128>` (`i128.rs:792`). -/
def add (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := new (u128SaturatingAdd self.get rhs)
/-- `Add<U128>` (`i128.rs:800`). -/
def addU128 (self rhs : U128Bpf) : U128Bpf := new (u128SaturatingAdd self.get rhs.get)
/-- `Sub<u128>` (`i128.rs:808`). -/
def sub (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := new (u128SaturatingSub self.get rhs)
/-- `Sub<U128>` (`i128.rs:816`). -/
def subU128 (self rhs : U128Bpf) : U128Bpf := new (u128SaturatingSub self.get rhs.get)
/-- `Mul<u128>` (`i128.rs:824`). -/
def mul (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := new (u128SaturatingMul self.get rhs)
/-- `Mul<U128>` (`i128.rs:832`). -/
def mulU128 (self rhs : U128Bpf) : U128Bpf := new (u128SaturatingMul self.get rhs.get)
/-- `Div<u128>` (`i128.rs:840`): `Self::new(self.get() / rhs)`, panics on zero. -/
def div (self : U128Bpf) (rhs : BitVec 128) : Except RustPanic U128Bpf :=
  (u128Div self.get rhs).map new
/-- `Div<U128>` (`i128.rs:848`). -/
def divU128 (self rhs : U128Bpf) : Except RustPanic U128Bpf := (u128Div self.get rhs.get).map new
/-- `AddAssign<u128>` (`i128.rs:855`). -/
def addAssign (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := add self rhs
/-- `SubAssign<u128>` (`i128.rs:862`). -/
def subAssign (self : U128Bpf) (rhs : BitVec 128) : U128Bpf := sub self rhs

/-- The amount the two halves hold (abstraction function, not Rust code). -/
def toNat (self : U128Bpf) : Nat := self.get.toNat

end U128Bpf

/-! ## `#[cfg(kani)] pub struct I128(i128)` (`i128.rs:23`) -/

/-- The Kani signed wrapper: a transparent newtype over the primitive. -/
structure I128Kani where
  val : BitVec 128
  deriving DecidableEq, Repr

namespace I128Kani
open Prim

/-- `ZERO` (`i128.rs:27`). -/
def ZERO : I128Kani := ⟨0⟩
/-- `MIN` (`i128.rs:28`). -/
def MIN : I128Kani := ⟨i128Min⟩
/-- `MAX` (`i128.rs:29`). -/
def MAX : I128Kani := ⟨i128Max⟩
/-- `new` (`i128.rs:32`). -/
def new (val : BitVec 128) : I128Kani := ⟨val⟩
/-- `get` (`i128.rs:37`). -/
def get (self : I128Kani) : BitVec 128 := self.val
/-- `set` (`i128.rs:42`). -/
def set (_self : I128Kani) (val : BitVec 128) : I128Kani := ⟨val⟩
/-- `checked_add` (`i128.rs:47`). -/
def checkedAdd (self : I128Kani) (rhs : BitVec 128) : Option I128Kani :=
  (i128CheckedAdd self.val rhs).map new
/-- `checked_sub` (`i128.rs:52`). -/
def checkedSub (self : I128Kani) (rhs : BitVec 128) : Option I128Kani :=
  (i128CheckedSub self.val rhs).map new
/-- `checked_mul` (`i128.rs:57`). -/
def checkedMul (self : I128Kani) (rhs : BitVec 128) : Option I128Kani :=
  (i128CheckedMul self.val rhs).map new
/-- `checked_div` (`i128.rs:62`). -/
def checkedDiv (self : I128Kani) (rhs : BitVec 128) : Option I128Kani :=
  (i128CheckedDiv self.val rhs).map new
/-- `saturating_add` (`i128.rs:67`). -/
def saturatingAdd (self : I128Kani) (rhs : BitVec 128) : I128Kani := ⟨i128SaturatingAdd self.val rhs⟩
/-- `saturating_add_i128` (`i128.rs:72`). -/
def saturatingAddI128 (self rhs : I128Kani) : I128Kani := ⟨i128SaturatingAdd self.val rhs.val⟩
/-- `saturating_sub` (`i128.rs:77`). -/
def saturatingSub (self : I128Kani) (rhs : BitVec 128) : I128Kani := ⟨i128SaturatingSub self.val rhs⟩
/-- `saturating_sub_i128` (`i128.rs:82`). -/
def saturatingSubI128 (self rhs : I128Kani) : I128Kani := ⟨i128SaturatingSub self.val rhs.val⟩
/-- `wrapping_add` (`i128.rs:87`). -/
def wrappingAdd (self : I128Kani) (rhs : BitVec 128) : I128Kani := ⟨i128WrappingAdd self.val rhs⟩
/-- `abs` (`i128.rs:92`). -/
def abs (self : I128Kani) : I128Kani := ⟨i128SaturatingAbs self.val⟩
/-- `unsigned_abs` (`i128.rs:97`). -/
def unsignedAbs (self : I128Kani) : BitVec 128 := i128UnsignedAbs self.val
/-- `is_zero` (`i128.rs:102`): `self.0 == 0`. -/
def isZero (self : I128Kani) : Bool := self.val == 0
/-- `is_negative` (`i128.rs:107`): `self.0 < 0`. -/
def isNegative (self : I128Kani) : Bool := i128IsNeg self.val
/-- `is_positive` (`i128.rs:112`): `self.0 > 0`. -/
def isPositive (self : I128Kani) : Bool := decide (0 < self.val.toInt)
/-- `Default` (`i128.rs:125`). -/
def default : I128Kani := ZERO
/-- `Debug` (`i128.rs:132`). -/
def debugFmt (self : I128Kani) : String := "I128(" ++ toString self.val.toInt ++ ")"
/-- `Display` (`i128.rs:139`). -/
def displayFmt (self : I128Kani) : String := toString self.val.toInt
/-- `From<i128>` (`i128.rs:146`). -/
def fromI128 (val : BitVec 128) : I128Kani := ⟨val⟩
/-- `From<i64>` (`i128.rs:153`). -/
def fromI64 (val : BitVec 64) : I128Kani := ⟨i64AsI128 val⟩
/-- `From<I128> for i128` (`i128.rs:160`). -/
def intoI128 (self : I128Kani) : BitVec 128 := self.val
/-- `Ord` (`i128.rs:174`). -/
def cmp (self other : I128Kani) : Ordering := i128Cmp self.val other.val
/-- `PartialOrd` (`i128.rs:167`). -/
def partialCmp (self other : I128Kani) : Option Ordering := some (cmp self other)
/-- Derived `PartialEq` (`i128.rs:22`). -/
def eq (self other : I128Kani) : Bool := self.val == other.val
/-- `Add<i128>` (`i128.rs:182`). -/
def add (self : I128Kani) (rhs : BitVec 128) : I128Kani := ⟨i128SaturatingAdd self.val rhs⟩
/-- `Add<I128>` (`i128.rs:190`). -/
def addI128 (self rhs : I128Kani) : I128Kani := ⟨i128SaturatingAdd self.val rhs.val⟩
/-- `Sub<i128>` (`i128.rs:198`). -/
def sub (self : I128Kani) (rhs : BitVec 128) : I128Kani := ⟨i128SaturatingSub self.val rhs⟩
/-- `Sub<I128>` (`i128.rs:206`). -/
def subI128 (self rhs : I128Kani) : I128Kani := ⟨i128SaturatingSub self.val rhs.val⟩
/-- `Neg` (`i128.rs:214`). -/
def neg (self : I128Kani) : I128Kani := ⟨i128SaturatingNeg self.val⟩
/-- `AddAssign<i128>` (`i128.rs:221`). -/
def addAssign (self : I128Kani) (rhs : BitVec 128) : I128Kani := add self rhs
/-- `SubAssign<i128>` (`i128.rs:228`). -/
def subAssign (self : I128Kani) (rhs : BitVec 128) : I128Kani := sub self rhs

/-- The signed amount held (abstraction function, not Rust code). -/
def toInt (self : I128Kani) : Int := self.val.toInt

end I128Kani

/-! ## `#[cfg(kani)] pub struct U128(u128)` (`i128.rs:397`) -/

/-- The Kani unsigned wrapper: a transparent newtype over the primitive. -/
structure U128Kani where
  val : BitVec 128
  deriving DecidableEq, Repr

namespace U128Kani
open Prim

/-- `ZERO` (`i128.rs:401`). -/
def ZERO : U128Kani := ⟨0⟩
/-- `MAX` (`i128.rs:402`). -/
def MAX : U128Kani := ⟨u128Max⟩
/-- `new` (`i128.rs:405`). -/
def new (val : BitVec 128) : U128Kani := ⟨val⟩
/-- `get` (`i128.rs:410`). -/
def get (self : U128Kani) : BitVec 128 := self.val
/-- `set` (`i128.rs:415`). -/
def set (_self : U128Kani) (val : BitVec 128) : U128Kani := ⟨val⟩
/-- `checked_add` (`i128.rs:420`). -/
def checkedAdd (self : U128Kani) (rhs : BitVec 128) : Option U128Kani :=
  (u128CheckedAdd self.val rhs).map new
/-- `checked_sub` (`i128.rs:425`). -/
def checkedSub (self : U128Kani) (rhs : BitVec 128) : Option U128Kani :=
  (u128CheckedSub self.val rhs).map new
/-- `checked_mul` (`i128.rs:430`). -/
def checkedMul (self : U128Kani) (rhs : BitVec 128) : Option U128Kani :=
  (u128CheckedMul self.val rhs).map new
/-- `checked_div` (`i128.rs:435`). -/
def checkedDiv (self : U128Kani) (rhs : BitVec 128) : Option U128Kani :=
  (u128CheckedDiv self.val rhs).map new
/-- `saturating_add` (`i128.rs:440`). -/
def saturatingAdd (self : U128Kani) (rhs : BitVec 128) : U128Kani := ⟨u128SaturatingAdd self.val rhs⟩
/-- `saturating_add_u128` (`i128.rs:445`). -/
def saturatingAddU128 (self rhs : U128Kani) : U128Kani := ⟨u128SaturatingAdd self.val rhs.val⟩
/-- `saturating_sub` (`i128.rs:450`). -/
def saturatingSub (self : U128Kani) (rhs : BitVec 128) : U128Kani := ⟨u128SaturatingSub self.val rhs⟩
/-- `saturating_sub_u128` (`i128.rs:455`). -/
def saturatingSubU128 (self rhs : U128Kani) : U128Kani := ⟨u128SaturatingSub self.val rhs.val⟩
/-- `saturating_mul` (`i128.rs:460`). -/
def saturatingMul (self : U128Kani) (rhs : BitVec 128) : U128Kani := ⟨u128SaturatingMul self.val rhs⟩
/-- `wrapping_add` (`i128.rs:465`). -/
def wrappingAdd (self : U128Kani) (rhs : BitVec 128) : U128Kani := ⟨u128WrappingAdd self.val rhs⟩
/-- `max` (`i128.rs:470`): `if self.0 >= rhs.0 { self } else { rhs }`. -/
def max (self rhs : U128Kani) : U128Kani := if rhs.val.ule self.val then self else rhs
/-- `min` (`i128.rs:479`): `if self.0 <= rhs.0 { self } else { rhs }`. -/
def min (self rhs : U128Kani) : U128Kani := if self.val.ule rhs.val then self else rhs
/-- `is_zero` (`i128.rs:488`). -/
def isZero (self : U128Kani) : Bool := self.val == 0
/-- `Default` (`i128.rs:495`). -/
def default : U128Kani := ZERO
/-- `Debug` (`i128.rs:502`). -/
def debugFmt (self : U128Kani) : String := "U128(" ++ toString self.val.toNat ++ ")"
/-- `Display` (`i128.rs:509`). -/
def displayFmt (self : U128Kani) : String := toString self.val.toNat
/-- `From<u128>` (`i128.rs:516`). -/
def fromU128 (val : BitVec 128) : U128Kani := ⟨val⟩
/-- `From<u64>` (`i128.rs:523`). -/
def fromU64 (val : BitVec 64) : U128Kani := ⟨u64AsU128 val⟩
/-- `From<U128> for u128` (`i128.rs:530`). -/
def intoU128 (self : U128Kani) : BitVec 128 := self.val
/-- `Ord` (`i128.rs:544`). -/
def cmp (self other : U128Kani) : Ordering := u128Cmp self.val other.val
/-- `PartialOrd` (`i128.rs:537`). -/
def partialCmp (self other : U128Kani) : Option Ordering := some (cmp self other)
/-- Derived `PartialEq` (`i128.rs:396`). -/
def eq (self other : U128Kani) : Bool := self.val == other.val
/-- `Add<u128>` (`i128.rs:552`). -/
def add (self : U128Kani) (rhs : BitVec 128) : U128Kani := ⟨u128SaturatingAdd self.val rhs⟩
/-- `Add<U128>` (`i128.rs:560`). -/
def addU128 (self rhs : U128Kani) : U128Kani := ⟨u128SaturatingAdd self.val rhs.val⟩
/-- `Sub<u128>` (`i128.rs:568`). -/
def sub (self : U128Kani) (rhs : BitVec 128) : U128Kani := ⟨u128SaturatingSub self.val rhs⟩
/-- `Sub<U128>` (`i128.rs:576`). -/
def subU128 (self rhs : U128Kani) : U128Kani := ⟨u128SaturatingSub self.val rhs.val⟩
/-- `Mul<u128>` (`i128.rs:584`). -/
def mul (self : U128Kani) (rhs : BitVec 128) : U128Kani := ⟨u128SaturatingMul self.val rhs⟩
/-- `Mul<U128>` (`i128.rs:592`). -/
def mulU128 (self rhs : U128Kani) : U128Kani := ⟨u128SaturatingMul self.val rhs.val⟩
/-- `Div<u128>` (`i128.rs:600`): `Self(self.0 / rhs)`, panics on zero. -/
def div (self : U128Kani) (rhs : BitVec 128) : Except RustPanic U128Kani :=
  (u128Div self.val rhs).map new
/-- `Div<U128>` (`i128.rs:608`). -/
def divU128 (self rhs : U128Kani) : Except RustPanic U128Kani := (u128Div self.val rhs.val).map new
/-- `AddAssign<u128>` (`i128.rs:615`). -/
def addAssign (self : U128Kani) (rhs : BitVec 128) : U128Kani := add self rhs
/-- `SubAssign<u128>` (`i128.rs:622`). -/
def subAssign (self : U128Kani) (rhs : BitVec 128) : U128Kani := sub self rhs

/-- The amount held (abstraction function, not Rust code). -/
def toNat (self : U128Kani) : Nat := self.val.toNat

end U128Kani

end ColadaEngine.Percolator
