import ColadaEngine.Spec.Basic

/-!
# `percolator/src/i128.rs`: what the 128-bit wrapper types mean

The Rust file defines two wrappers, `I128` and `U128`, that every signed and unsigned money
field of the engine is stored in (`pnl`, `position_size`, `funding_index`, `fee_credits`,
`capital`, `vault`, `c_tot`, ...). Each exists twice: a `#[cfg(kani)]` newtype around the
primitive and a `#[cfg(not(kani))]` (on-chain) struct of two `u64` halves.

This file gives the meaning of every operation on unbounded integers: a value is an `Int`
(signed) or a `Nat` (unsigned) and an operation is the exact mathematical result, then
checked (`none` out of range), clamped (saturating) or reduced modulo `2^128` (wrapping).
The bit-level models of both Rust variants are in `I128Limbs.lean`; their agreement with
this file is proved in `Proofs/I128.lean`.

Domain: an `I128` input is an `Int` in `[I128.MIN, I128.MAX]` and a `U128` input is a `Nat`
at most `U128.MAX`; the Rust types make any other input impossible.
-/
namespace ColadaEngine.Percolator

/-- A Rust panic: the whole instruction aborts and the runtime rolls the state back. -/
inductive RustPanic where
  /-- `attempt to divide by zero` from the `/` operator. -/
  | divideByZero
  deriving DecidableEq, Repr

/-! ## Signed: `I128` -/
namespace I128

/-- `i128::MIN`, `I128::MIN` (`i128.rs:28`, `i128.rs:244`). -/
def MIN : Int := -2 ^ 127
/-- `i128::MAX`, `I128::MAX` (`i128.rs:29`, `i128.rs:245`). -/
def MAX : Int := 2 ^ 127 - 1
/-- `I128::ZERO` (`i128.rs:27`, `i128.rs:243`). -/
def ZERO : Int := 0

/-- A value an `i128` can hold. -/
def InRange (x : Int) : Prop := MIN ≤ x ∧ x ≤ MAX

instance (x : Int) : Decidable (InRange x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The exact result if an `i128` can hold it. -/
def checked (x : Int) : Option Int := if InRange x then some x else none

/-- The exact result pushed to the nearest bound. -/
def clamp (x : Int) : Int := if x < MIN then MIN else if MAX < x then MAX else x

/-- The exact result reduced into `[MIN, MAX]` modulo `2^128` (two's complement wrap). -/
def wrap (x : Int) : Int := (x + 2 ^ 127) % 2 ^ 128 - 2 ^ 127

/-- `I128::new` (`i128.rs:32`, `i128.rs:248`): stores a signed amount. -/
def new (val : Int) : Int := val

/-- `I128::get` (`i128.rs:37`, `i128.rs:253`): reads the stored signed amount back. -/
def get (self : Int) : Int := self

/-- `I128::set` (`i128.rs:42`, `i128.rs:259`): overwrites the stored amount; the new state. -/
def set (_self : Int) (val : Int) : Int := val

/-- `I128::checked_add` (`i128.rs:47`, `i128.rs:265`): `self + rhs`, `none` if it leaves `i128`. -/
def checkedAdd (self rhs : Int) : Option Int := checked (self + rhs)

/-- `I128::checked_sub` (`i128.rs:52`, `i128.rs:270`): `self - rhs`, `none` if it leaves `i128`. -/
def checkedSub (self rhs : Int) : Option Int := checked (self - rhs)

/-- `I128::checked_mul` (`i128.rs:57`, `i128.rs:275`): `self * rhs`, `none` if it leaves `i128`. -/
def checkedMul (self rhs : Int) : Option Int := checked (self * rhs)

/-- `I128::checked_div` (`i128.rs:62`, `i128.rs:280`): quotient rounded toward zero, `none`
when `rhs = 0` or the quotient leaves `i128` (only `MIN / -1`). -/
def checkedDiv (self rhs : Int) : Option Int :=
  if rhs = 0 then none else checked (self.tdiv rhs)

/-- `I128::saturating_add` (`i128.rs:67`, `i128.rs:285`): `self + rhs` clamped to the bounds. -/
def saturatingAdd (self rhs : Int) : Int := clamp (self + rhs)

/-- `I128::saturating_add_i128` (`i128.rs:72`, `i128.rs:290`): same, `rhs` given as an `I128`. -/
def saturatingAddI128 (self rhs : Int) : Int := clamp (self + rhs)

/-- `I128::saturating_sub` (`i128.rs:77`, `i128.rs:295`): `self - rhs` clamped to the bounds. -/
def saturatingSub (self rhs : Int) : Int := clamp (self - rhs)

/-- `I128::saturating_sub_i128` (`i128.rs:82`, `i128.rs:300`): same, `rhs` given as an `I128`. -/
def saturatingSubI128 (self rhs : Int) : Int := clamp (self - rhs)

/-- `I128::wrapping_add` (`i128.rs:87`, `i128.rs:305`): `self + rhs` modulo `2^128`. -/
def wrappingAdd (self rhs : Int) : Int := wrap (self + rhs)

/-- `I128::abs` (`i128.rs:92`, `i128.rs:310`): `|self|` clamped, so `abs MIN = MAX`
(`i128::saturating_abs`). -/
def abs (self : Int) : Int := clamp (self.natAbs : Int)

/-- `I128::unsigned_abs` (`i128.rs:97`, `i128.rs:315`): `|self|` as a `u128`, exact for every
`i128` including `MIN` (`2^127`). -/
def unsignedAbs (self : Int) : Nat := self.natAbs

/-- `I128::is_zero` (`i128.rs:102`, `i128.rs:320`). -/
def isZero (self : Int) : Bool := self == 0

/-- `I128::is_negative` (`i128.rs:107`, `i128.rs:325`). -/
def isNegative (self : Int) : Bool := decide (self < 0)

/-- `I128::is_positive` (`i128.rs:112`, `i128.rs:330`): strictly positive. -/
def isPositive (self : Int) : Bool := decide (0 < self)

/-- `impl Default for I128` (`i128.rs:125`, `i128.rs:337`): `ZERO`. -/
def default : Int := ZERO

/-- `impl Debug for I128` (`i128.rs:132`, `i128.rs:344`): `I128(<decimal>)`. -/
def debugFmt (self : Int) : String := "I128(" ++ toString self ++ ")"

/-- `impl Display for I128` (`i128.rs:139`, `i128.rs:351`): the decimal value. -/
def displayFmt (self : Int) : String := toString self

/-- `impl From<i128> for I128` (`i128.rs:146`, `i128.rs:358`). -/
def fromI128 (val : Int) : Int := val

/-- `impl From<i64> for I128` (`i128.rs:153`, `i128.rs:365`): every `i64` fits. -/
def fromI64 (val : Int) : Int := val

/-- `impl From<I128> for i128` (`i128.rs:160`, `i128.rs:372`). -/
def intoI128 (self : Int) : Int := self

/-- `impl PartialEq for I128` (derived, `i128.rs:22`, `i128.rs:238`). -/
def eq (self other : Int) : Bool := self == other

/-- `impl Ord for I128` (`i128.rs:174`, `i128.rs:386`): the integer order. -/
def cmp (self other : Int) : Ordering := compare self other

/-- `impl PartialOrd for I128` (`i128.rs:167`, `i128.rs:379`): always `Some (cmp ..)`. -/
def partialCmp (self other : Int) : Option Ordering := some (cmp self other)

/-- `impl Add<i128> for I128` (`i128.rs:182`, `i128.rs:871`): `+` SATURATES.
`type Output = Self` (`i128.rs:870`) of `fn add`: the result has the operand's type. -/
def add (self rhs : Int) : Int := clamp (self + rhs)

/-- `impl Add<I128> for I128` (`i128.rs:190`, `i128.rs:879`): `+` SATURATES.
`type Output = Self` (`i128.rs:878`) of `fn add`: the result has the operand's type. -/
def addI128 (self rhs : Int) : Int := clamp (self + rhs)

/-- `impl Sub<i128> for I128` (`i128.rs:198`, `i128.rs:887`): `-` SATURATES.
`type Output = Self` (`i128.rs:886`) of `fn sub`: the result has the operand's type. -/
def sub (self rhs : Int) : Int := clamp (self - rhs)

/-- `impl Sub<I128> for I128` (`i128.rs:206`, `i128.rs:895`): `-` SATURATES.
`type Output = Self` (`i128.rs:894`) of `fn sub`: the result has the operand's type. -/
def subI128 (self rhs : Int) : Int := clamp (self - rhs)

/-- `impl Mul<i128> for I128` (`i128.rs:903`, on-chain variant only): `*` SATURATES.
`type Output = Self` (`i128.rs:902`) of `fn mul`: the result has the operand's type. -/
def mul (self rhs : Int) : Int := clamp (self * rhs)

/-- `impl Neg for I128` (`i128.rs:214`, `i128.rs:911`): `-self` clamped, so `-MIN = MAX`.
`type Output = Self` (`i128.rs:910`) of `fn neg`: the result has the operand's type. -/
def neg (self : Int) : Int := clamp (-self)

/-- `impl AddAssign<i128> for I128` (`i128.rs:221`, `i128.rs:918`): `*self = *self + rhs`. -/
def addAssign (self rhs : Int) : Int := add self rhs

/-- `impl SubAssign<i128> for I128` (`i128.rs:228`, `i128.rs:925`): `*self = *self - rhs`. -/
def subAssign (self rhs : Int) : Int := sub self rhs

end I128

/-! ## Unsigned: `U128` -/
namespace U128

/-- `u128::MAX`, `U128::MAX` (`i128.rs:402`, `i128.rs:640`). -/
def MAX : Nat := 2 ^ 128 - 1
/-- `U128::ZERO` (`i128.rs:401`, `i128.rs:639`). -/
def ZERO : Nat := 0

/-- A value a `u128` can hold. -/
def InRange (x : Nat) : Prop := x ≤ MAX

instance (x : Nat) : Decidable (InRange x) := inferInstanceAs (Decidable (_ ≤ _))

/-- The exact result if a `u128` can hold it. -/
def checked (x : Nat) : Option Nat := if InRange x then some x else none

/-- `U128::new` (`i128.rs:405`, `i128.rs:643`): stores an amount. -/
def new (val : Nat) : Nat := val

/-- `U128::get` (`i128.rs:410`, `i128.rs:648`): reads the stored amount back. -/
def get (self : Nat) : Nat := self

/-- `U128::set` (`i128.rs:415`, `i128.rs:653`): overwrites the stored amount; the new state. -/
def set (_self : Nat) (val : Nat) : Nat := val

/-- `U128::checked_add` (`i128.rs:420`, `i128.rs:659`): `none` above `u128::MAX`. -/
def checkedAdd (self rhs : Nat) : Option Nat := checked (self + rhs)

/-- `U128::checked_sub` (`i128.rs:425`, `i128.rs:664`): `none` below zero. -/
def checkedSub (self rhs : Nat) : Option Nat := if rhs ≤ self then some (self - rhs) else none

/-- `U128::checked_mul` (`i128.rs:430`, `i128.rs:669`): `none` above `u128::MAX`. -/
def checkedMul (self rhs : Nat) : Option Nat := checked (self * rhs)

/-- `U128::checked_div` (`i128.rs:435`, `i128.rs:674`): floor quotient, `none` when `rhs = 0`. -/
def checkedDiv (self rhs : Nat) : Option Nat := if rhs = 0 then none else some (self / rhs)

/-- `U128::saturating_add` (`i128.rs:440`, `i128.rs:679`): sum capped at `u128::MAX`. -/
def saturatingAdd (self rhs : Nat) : Nat := if self + rhs ≤ MAX then self + rhs else MAX

/-- `U128::saturating_add_u128` (`i128.rs:445`, `i128.rs:684`): same, `rhs` given as a `U128`. -/
def saturatingAddU128 (self rhs : Nat) : Nat := if self + rhs ≤ MAX then self + rhs else MAX

/-- `U128::saturating_sub` (`i128.rs:450`, `i128.rs:689`): difference floored at zero. -/
def saturatingSub (self rhs : Nat) : Nat := self - rhs

/-- `U128::saturating_sub_u128` (`i128.rs:455`, `i128.rs:694`): same, `rhs` given as a `U128`. -/
def saturatingSubU128 (self rhs : Nat) : Nat := self - rhs

/-- `U128::saturating_mul` (`i128.rs:460`, `i128.rs:699`): product capped at `u128::MAX`. -/
def saturatingMul (self rhs : Nat) : Nat := if self * rhs ≤ MAX then self * rhs else MAX

/-- `U128::wrapping_add` (`i128.rs:465`, `i128.rs:704`): sum modulo `2^128`. -/
def wrappingAdd (self rhs : Nat) : Nat := (self + rhs) % 2 ^ 128

/-- `U128::max` (`i128.rs:470`, `i128.rs:709`): `self` when `self ≥ rhs`, else `rhs`. -/
def max (self rhs : Nat) : Nat := if self ≥ rhs then self else rhs

/-- `U128::min` (`i128.rs:479`, `i128.rs:718`): `self` when `self ≤ rhs`, else `rhs`. -/
def min (self rhs : Nat) : Nat := if self ≤ rhs then self else rhs

/-- `U128::is_zero` (`i128.rs:488`, `i128.rs:727`). -/
def isZero (self : Nat) : Bool := self == 0

/-- `impl Default for U128` (`i128.rs:495`, `i128.rs:734`): `ZERO`. -/
def default : Nat := ZERO

/-- `impl Debug for U128` (`i128.rs:502`, `i128.rs:741`): `U128(<decimal>)`. -/
def debugFmt (self : Nat) : String := "U128(" ++ toString self ++ ")"

/-- `impl Display for U128` (`i128.rs:509`, `i128.rs:748`): the decimal value. -/
def displayFmt (self : Nat) : String := toString self

/-- `impl From<u128> for U128` (`i128.rs:516`, `i128.rs:755`). -/
def fromU128 (val : Nat) : Nat := val

/-- `impl From<u64> for U128` (`i128.rs:523`, `i128.rs:762`): every `u64` fits. -/
def fromU64 (val : Nat) : Nat := val

/-- `impl From<U128> for u128` (`i128.rs:530`, `i128.rs:769`). -/
def intoU128 (self : Nat) : Nat := self

/-- `impl PartialEq for U128` (derived, `i128.rs:396`, `i128.rs:634`). -/
def eq (self other : Nat) : Bool := self == other

/-- `impl Ord for U128` (`i128.rs:544`, `i128.rs:783`): the integer order. -/
def cmp (self other : Nat) : Ordering := compare self other

/-- `impl PartialOrd for U128` (`i128.rs:537`, `i128.rs:776`): always `Some (cmp ..)`. -/
def partialCmp (self other : Nat) : Option Ordering := some (cmp self other)

/-- `impl Add<u128> for U128` (`i128.rs:552`, `i128.rs:792`): `+` SATURATES at `u128::MAX`.
`type Output = Self` (`i128.rs:791`) of `fn add`: the result has the operand's type. -/
def add (self rhs : Nat) : Nat := if self + rhs ≤ MAX then self + rhs else MAX

/-- `impl Add<U128> for U128` (`i128.rs:560`, `i128.rs:800`): `+` SATURATES at `u128::MAX`.
`type Output = Self` (`i128.rs:799`) of `fn add`: the result has the operand's type. -/
def addU128 (self rhs : Nat) : Nat := if self + rhs ≤ MAX then self + rhs else MAX

/-- `impl Sub<u128> for U128` (`i128.rs:568`, `i128.rs:808`): `-` SATURATES at zero, so taking
more than the balance silently leaves 0 instead of failing.
`type Output = Self` (`i128.rs:807`) of `fn sub`: the result has the operand's type. -/
def sub (self rhs : Nat) : Nat := self - rhs

/-- `impl Sub<U128> for U128` (`i128.rs:576`, `i128.rs:816`): `-` SATURATES at zero.
`type Output = Self` (`i128.rs:815`) of `fn sub`: the result has the operand's type. -/
def subU128 (self rhs : Nat) : Nat := self - rhs

/-- `impl Mul<u128> for U128` (`i128.rs:584`, `i128.rs:824`): `*` SATURATES at `u128::MAX`.
`type Output = Self` (`i128.rs:823`) of `fn mul`: the result has the operand's type. -/
def mul (self rhs : Nat) : Nat := if self * rhs ≤ MAX then self * rhs else MAX

/-- `impl Mul<U128> for U128` (`i128.rs:592`, `i128.rs:832`): `*` SATURATES at `u128::MAX`.
`type Output = Self` (`i128.rs:831`) of `fn mul`: the result has the operand's type. -/
def mulU128 (self rhs : Nat) : Nat := if self * rhs ≤ MAX then self * rhs else MAX

/-- `impl Div<u128> for U128` (`i128.rs:600`, `i128.rs:840`): floor quotient; a zero divisor
PANICS.
`type Output = Self` (`i128.rs:839`) of `fn div`: the result has the operand's type. -/
def div (self rhs : Nat) : Except RustPanic Nat :=
  if rhs = 0 then .error .divideByZero else .ok (self / rhs)

/-- `impl Div<U128> for U128` (`i128.rs:608`, `i128.rs:848`): floor quotient; a zero divisor
PANICS.
`type Output = Self` (`i128.rs:847`) of `fn div`: the result has the operand's type. -/
def divU128 (self rhs : Nat) : Except RustPanic Nat :=
  if rhs = 0 then .error .divideByZero else .ok (self / rhs)

/-- `impl AddAssign<u128> for U128` (`i128.rs:615`, `i128.rs:855`): `*self = *self + rhs`. -/
def addAssign (self rhs : Nat) : Nat := add self rhs

/-- `impl SubAssign<u128> for U128` (`i128.rs:622`, `i128.rs:862`): `*self = *self - rhs`. -/
def subAssign (self rhs : Nat) : Nat := sub self rhs

end U128

end ColadaEngine.Percolator
