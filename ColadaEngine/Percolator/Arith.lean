/-
  Integer operations used by `percolator/src/colada.rs` and `percolator/src/i128.rs`,
  modelled over unbounded `Nat` / `Int` with the bounds of each Rust width.

  Conventions (they hold for every function below):
  * an unsigned value of width `w` is a `Nat` in `[0, 2^w)`, a signed one an `Int` in
    `[-2^(w-1), 2^(w-1))`; the functions assume their arguments are in range (the callers'
    well-formedness predicates state it) and always return a value in range;
  * `saturating_*` clamps to the width, `checked_*` returns `none` on overflow,
    `wrapping_*` and `as` casts reduce modulo `2^w` (two's complement for signed targets);
  * the crate is built with `overflow-checks = true` (`Cargo.toml`, `[profile.release]`,
    inherited by `[profile.sbf]`), so a plain Rust `+`, `-`, `*` or unary `-` PANICS on
    overflow: those operators are the `*_strict` functions here and return `none` for a panic;
  * Rust signed division truncates toward zero (`Int.tdiv`), not Lean's `/` on `Int`
    (Euclidean): every signed division below uses `Int.tdiv`.
  * The `U128` / `I128` wrappers of `i128.rs` add nothing: `get`/`new` are the identity on the
    value, and their `+`, `-`, unary `-` operators are SATURATING (`i128.rs`, `impl Add`,
    `impl Sub`, `impl Neg`), so `self.vault + x` in `colada.rs` is `u128_sat_add`.
-/
import ColadaEngine.Spec.Basic

namespace ColadaEngine.Percolator

/-! ## Width bounds -/

def U8_MAX : Nat := 2 ^ 8 - 1
def U16_MAX : Nat := 2 ^ 16 - 1
def U32_MAX : Nat := 2 ^ 32 - 1
def U64_MAX : Nat := 2 ^ 64 - 1
def U128_MAX : Nat := 2 ^ 128 - 1
/-- `usize` is 64 bits on every target the crate is built for (x86_64 and SBF). -/
def USIZE_MAX : Nat := 2 ^ 64 - 1
def I64_MIN : Int := -(2 ^ 63)
def I64_MAX : Int := 2 ^ 63 - 1
def I128_MIN : Int := -(2 ^ 127)
def I128_MAX : Int := 2 ^ 127 - 1

/-- `x` fits an unsigned integer of `w` bits. -/
def InU (w : Nat) (x : Nat) : Prop := x < 2 ^ w
/-- `x` fits a signed integer of `w` bits (`w ≥ 1`). -/
def InI (w : Nat) (x : Int) : Prop := -(2 ^ (w - 1) : Int) ≤ x ∧ x < 2 ^ (w - 1)

instance (w x : Nat) : Decidable (InU w x) := inferInstanceAs (Decidable (x < 2 ^ w))
instance (w : Nat) (x : Int) : Decidable (InI w x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## Generic width operations -/

/-- Clamp an exact result into the unsigned width `w` (`saturating_*`). -/
def satU (w : Nat) (x : Int) : Nat :=
  if x < 0 then 0 else if x > (2 ^ w - 1 : Nat) then 2 ^ w - 1 else x.toNat

/-- Clamp an exact result into the signed width `w` (`saturating_*`). -/
def satI (w : Nat) (x : Int) : Int :=
  if x < -(2 ^ (w - 1) : Int) then -(2 ^ (w - 1) : Int)
  else if x > (2 ^ (w - 1) : Int) - 1 then (2 ^ (w - 1) : Int) - 1 else x

/-- `checked_*` on an unsigned width: the exact result if it fits, else `none`. -/
def chkU (w : Nat) (x : Int) : Option Nat :=
  if 0 ≤ x ∧ x < (2 ^ w : Nat) then some x.toNat else none

/-- `checked_*` on a signed width. -/
def chkI (w : Nat) (x : Int) : Option Int :=
  if -(2 ^ (w - 1) : Int) ≤ x ∧ x < (2 ^ (w - 1) : Int) then some x else none

/-- Reduce modulo `2^w` into the unsigned width (`wrapping_*`, `as uW`). -/
def wrapU (w : Nat) (x : Int) : Nat := (x % (2 ^ w : Nat)).toNat

/-- Reduce modulo `2^w` into the signed width, two's complement (`wrapping_*`, `as iW`). -/
def wrapI (w : Nat) (x : Int) : Int :=
  let r := wrapU w x
  if r < 2 ^ (w - 1) then (r : Int) else (r : Int) - (2 ^ w : Nat)

/-! ## u128 (`U128` wrapper and raw `u128`) -/

/-- `u128::saturating_add`; also `U128 + u128` and `U128 + U128` (`i128.rs`). -/
def u128_sat_add (a b : Nat) : Nat := satU 128 (a + b)
/-- `u128::saturating_sub`; also `U128 - u128` and `U128 - U128`. -/
def u128_sat_sub (a b : Nat) : Nat := satU 128 ((a : Int) - b)
/-- `u128::saturating_mul`. -/
def u128_sat_mul (a b : Nat) : Nat := satU 128 (a * b)
/-- `u128::checked_add`. -/
def u128_checked_add (a b : Nat) : Option Nat := chkU 128 (a + b)
/-- `u128::checked_sub`. -/
def u128_checked_sub (a b : Nat) : Option Nat := chkU 128 ((a : Int) - b)
/-- `u128::checked_mul`. -/
def u128_checked_mul (a b : Nat) : Option Nat := chkU 128 (a * b)
/-- `u128::checked_div` (`none` only for a zero divisor). -/
def u128_checked_div (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)
/-- `u128::wrapping_add`. -/
def u128_wrapping_add (a b : Nat) : Nat := wrapU 128 (a + b)
/-- Plain `a + b` on `u128` with `overflow-checks = true`: `none` is a panic. -/
def u128_add_strict (a b : Nat) : Option Nat := u128_checked_add a b
/-- Plain `a - b` on `u128`: `none` is a panic. -/
def u128_sub_strict (a b : Nat) : Option Nat := u128_checked_sub a b
/-- Plain `a * b` on `u128`: `none` is a panic. -/
def u128_mul_strict (a b : Nat) : Option Nat := u128_checked_mul a b
/-- Plain `a / b` on `u128`: `none` is the division-by-zero panic. -/
def u128_div_strict (a b : Nat) : Option Nat := u128_checked_div a b

/-! ## u64 / u32 / u16 / usize -/

def u64_sat_add (a b : Nat) : Nat := satU 64 (a + b)
def u64_sat_sub (a b : Nat) : Nat := satU 64 ((a : Int) - b)
def u64_sat_mul (a b : Nat) : Nat := satU 64 (a * b)
def u64_checked_add (a b : Nat) : Option Nat := chkU 64 (a + b)
def u64_checked_sub (a b : Nat) : Option Nat := chkU 64 ((a : Int) - b)
def u64_checked_mul (a b : Nat) : Option Nat := chkU 64 (a * b)
/-- `u64::abs_diff`. -/
def u64_abs_diff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def u64_add_strict (a b : Nat) : Option Nat := u64_checked_add a b
def u64_sub_strict (a b : Nat) : Option Nat := u64_checked_sub a b
def u16_sat_add (a b : Nat) : Nat := satU 16 (a + b)
def u16_sat_sub (a b : Nat) : Nat := satU 16 ((a : Int) - b)
def u32_sat_add (a b : Nat) : Nat := satU 32 (a + b)
def usize_add_strict (a b : Nat) : Option Nat := chkU 64 (a + b)
def usize_sub_strict (a b : Nat) : Option Nat := chkU 64 ((a : Int) - b)

/-! ## i128 (`I128` wrapper and raw `i128`) -/

/-- `i128::saturating_add`; also `I128 + i128`, `I128::saturating_add`. -/
def i128_sat_add (a b : Int) : Int := satI 128 (a + b)
/-- `i128::saturating_sub`; also `I128 - i128`, `I128::saturating_sub`. -/
def i128_sat_sub (a b : Int) : Int := satI 128 (a - b)
/-- `i128::saturating_mul`. -/
def i128_sat_mul (a b : Int) : Int := satI 128 (a * b)
/-- `i128::saturating_div`: truncating; only `MIN / -1` saturates (to `MAX`).
    A zero divisor panics in Rust: `none`. -/
def i128_sat_div (a b : Int) : Option Int := if b = 0 then none else some (satI 128 (a.tdiv b))
/-- `i128::saturating_neg`; also unary `-` on `I128`. -/
def i128_sat_neg (a : Int) : Int := satI 128 (-a)
/-- `i128::saturating_abs`; also `I128::abs`. -/
def i128_sat_abs (a : Int) : Int := satI 128 a.natAbs
/-- `i128::unsigned_abs` / `I128::unsigned_abs` (exact: `i128::MIN ↦ 2^127`). -/
def i128_unsigned_abs (a : Int) : Nat := a.natAbs
/-- `i128::checked_add`. -/
def i128_checked_add (a b : Int) : Option Int := chkI 128 (a + b)
/-- `i128::checked_sub`. -/
def i128_checked_sub (a b : Int) : Option Int := chkI 128 (a - b)
/-- `i128::checked_mul`. -/
def i128_checked_mul (a b : Int) : Option Int := chkI 128 (a * b)
/-- `i128::checked_div`: `none` for a zero divisor or `MIN / -1`; truncating. -/
def i128_checked_div (a b : Int) : Option Int := if b = 0 then none else chkI 128 (a.tdiv b)
/-- `i128::wrapping_add`. -/
def i128_wrapping_add (a b : Int) : Int := wrapI 128 (a + b)
/-- Plain `a + b` on `i128`: `none` is a panic. -/
def i128_add_strict (a b : Int) : Option Int := i128_checked_add a b
/-- Plain `a - b` on `i128`: `none` is a panic. -/
def i128_sub_strict (a b : Int) : Option Int := i128_checked_sub a b
/-- Plain `a * b` on `i128`: `none` is a panic. -/
def i128_mul_strict (a b : Int) : Option Int := i128_checked_mul a b
/-- Plain unary `-a` on `i128`: `none` (panic) for `i128::MIN`. -/
def i128_neg_strict (a : Int) : Option Int := chkI 128 (-a)

/-! ## i64 -/

/-- `i64::unsigned_abs`. -/
def i64_unsigned_abs (a : Int) : Nat := a.natAbs

/-! ## `as` casts (all reduce modulo the target width) -/

/-- `x as i128` for `x : u128`: values above `i128::MAX` wrap to negatives. -/
def u128_as_i128 (x : Nat) : Int := wrapI 128 x
/-- `x as u128` for `x : i128`: negatives wrap to `x + 2^128`. -/
def i128_as_u128 (x : Int) : Nat := wrapU 128 x
/-- `x as i128` for `x : u64` or `x : i64` or `x : u16`: exact (widening). -/
def widen_to_i128 (x : Int) : Int := x
/-- `x as u16` for `x : usize`. -/
def usize_as_u16 (x : Nat) : Nat := wrapU 16 x
/-- `x as u32` for `x : usize`. -/
def usize_as_u32 (x : Nat) : Nat := wrapU 32 x
/-- `x as u64` for `x : u16` / `usize` (exact on 64-bit targets). -/
def as_u64 (x : Nat) : Nat := wrapU 64 x
/-- `i128::try_from(x: u128)`: `none` above `i128::MAX`. -/
def i128_try_from_u128 (x : Nat) : Option Int := if (x : Int) ≤ I128_MAX then some x else none

/-! ## u64 bit operations used by the occupancy bitmap -/

/-- `u64::trailing_zeros` (64 for zero). -/
def u64_trailing_zeros (w : Nat) : Nat :=
  if w % 2 ^ 64 = 0 then 64 else go 64 (w % 2 ^ 64) 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, n => n
    | fuel + 1, v, n => if v % 2 = 1 then n else go fuel (v / 2) (n + 1)

/-- `!x` on `u64`. -/
def u64_not (x : Nat) : Nat := U64_MAX ^^^ (x % 2 ^ 64)
/-- `1u64 << b` for `b < 64`. -/
def u64_bit (b : Nat) : Nat := (1 <<< b) % 2 ^ 64

/-! ## Math helpers of `colada.rs` (lines 503–586) -/

/-- `colada.rs:507` `add_u128`: saturating sum. -/
def add_u128 (a b : Nat) : Nat := u128_sat_add a b
/-- `colada.rs:512` `sub_u128`: saturating difference (floors at zero). -/
def sub_u128 (a b : Nat) : Nat := u128_sat_sub a b
/-- `colada.rs:517` `mul_u128`: saturating product. -/
def mul_u128 (a b : Nat) : Nat := u128_sat_mul a b
-- `colada.rs:522` `div_u128` returns `Result`, so it is defined in `Types.lean` after `RiskError`.

/-- `colada.rs:531` `clamp_pos_i128`: the positive part of a signed amount. -/
def clamp_pos_i128 (v : Int) : Nat := if v > 0 then v.toNat else 0

/-- `colada.rs:564` `neg_i128_to_u128`: the magnitude of a negative amount (`i128::MIN ↦ 2^127`).
    For `v ≥ 0` the Rust `debug_assert!` is compiled out in release; `(-v) as u128` then wraps:
    `0 ↦ 0`, `v > 0 ↦ 2^128 - v`. -/
def neg_i128_to_u128 (v : Int) : Nat :=
  if v = I128_MIN then (I128_MAX.toNat) + 1 else i128_as_u128 (-v)

/-- `colada.rs:541` `clamp_neg_i128` (dead code in Rust): magnitude of the negative part. -/
def clamp_neg_i128 (v : Int) : Nat := if v < 0 then neg_i128_to_u128 v else 0

/-- `colada.rs:551` `saturating_abs_i128`: `|v|`, with `i128::MIN ↦ i128::MAX`. -/
def saturating_abs_i128 (v : Int) : Int := if v = I128_MIN then I128_MAX else v.natAbs

/-- `colada.rs:578` `u128_to_i128_clamped`: an unsigned amount as signed, clamped at `i128::MAX`. -/
def u128_to_i128_clamped (x : Nat) : Int := if (x : Int) > I128_MAX then I128_MAX else x

/-! ## Boundary examples -/

example : u128_sat_add U128_MAX 1 = U128_MAX := by decide
example : u128_sat_add 3 4 = 7 := by decide
example : u128_sat_sub 3 4 = 0 := by decide
example : u128_sat_mul (2 ^ 64) (2 ^ 64) = U128_MAX := by decide
example : u128_checked_add U128_MAX 1 = none := by decide
example : u128_checked_sub 0 1 = none := by decide
example : u128_checked_div 7 0 = none := by decide
example : u128_checked_div 7 2 = some 3 := by decide
example : u128_wrapping_add U128_MAX 2 = 1 := by decide
example : u64_sat_sub 5 9 = 0 := by decide
example : u64_sat_add U64_MAX 1 = U64_MAX := by decide
example : u64_abs_diff 3 10 = 7 := by decide
example : u16_sat_add U16_MAX 1 = U16_MAX := by decide
example : u16_sat_sub 0 1 = 0 := by decide
example : i128_sat_add I128_MAX 1 = I128_MAX := by decide
example : i128_sat_sub I128_MIN 1 = I128_MIN := by decide
example : i128_sat_sub 0 I128_MIN = I128_MAX := by decide
example : i128_sat_mul I128_MIN (-1) = I128_MAX := by decide
example : i128_sat_div I128_MIN (-1) = some I128_MAX := by decide
example : i128_sat_div (-7) 2 = some (-3) := by decide
example : i128_sat_div 7 0 = none := by decide
example : i128_sat_neg I128_MIN = I128_MAX := by decide
example : i128_sat_abs I128_MIN = I128_MAX := by decide
example : i128_unsigned_abs I128_MIN = 2 ^ 127 := by decide
example : i128_checked_div I128_MIN (-1) = none := by decide
example : i128_checked_div (-7) 2 = some (-3) := by decide
example : i128_checked_mul I128_MAX 2 = none := by decide
example : i128_checked_add I128_MAX 0 = some I128_MAX := by decide
example : i128_wrapping_add I128_MAX 1 = I128_MIN := by decide
example : i128_neg_strict I128_MIN = none := by decide
example : u128_as_i128 (2 ^ 127) = I128_MIN := by decide
example : u128_as_i128 U128_MAX = -1 := by decide
example : u128_as_i128 (2 ^ 127 - 1) = I128_MAX := by decide
example : i128_as_u128 (-1) = U128_MAX := by decide
example : usize_as_u16 65536 = 0 := by decide
example : usize_as_u16 4096 = 4096 := by decide
example : i128_try_from_u128 (2 ^ 127) = none := by decide
example : i128_try_from_u128 (2 ^ 127 - 1) = some I128_MAX := by decide
example : u64_trailing_zeros 0 = 64 := by decide
example : u64_trailing_zeros 8 = 3 := by decide
example : u64_trailing_zeros (2 ^ 63) = 63 := by decide
example : u64_not 0 = U64_MAX := by decide
example : u64_not (u64_bit 0) = U64_MAX - 1 := by decide
example : clamp_pos_i128 (-5) = 0 := by decide
example : clamp_pos_i128 5 = 5 := by decide
example : neg_i128_to_u128 I128_MIN = 2 ^ 127 := by decide
example : neg_i128_to_u128 (-5) = 5 := by decide
example : neg_i128_to_u128 0 = 0 := by decide
example : neg_i128_to_u128 5 = 2 ^ 128 - 5 := by decide
example : saturating_abs_i128 I128_MIN = I128_MAX := by decide
example : saturating_abs_i128 (-5) = 5 := by decide
example : u128_to_i128_clamped U128_MAX = I128_MAX := by decide
example : u128_to_i128_clamped (2 ^ 127 - 1) = I128_MAX := by decide
example : u128_to_i128_clamped 5 = 5 := by decide

end ColadaEngine.Percolator
