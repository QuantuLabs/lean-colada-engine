/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Shared.RustCore.Basic

/-!
# Shared models of the integer methods of Rust `core::num`

The translator does not translate the functions of Rust's `core` library: each extraction of the
engine supplies a Lean body for the ones it calls. This file holds one model per such function of
`core::num` (the body the extractions use most often), named after the translator's name under the
namespace `RustCore`, with a docstring quoting the Rust documentation of the function and a
theorem that gives its result for every input in terms of integers. The program builds with
`overflow-checks = true` (`Cargo.toml`, `[profile.release]`), so an arithmetic overflow panics:
the models return `fail .integerOverflow` there.

Each model is compared with the real compiler on edge and pseudo-random inputs
(`tests/rustcore/`). The file does not establish that an extraction uses these bodies: that is the
equality, extraction by extraction, kept with the extractions.
-/

@[expose] public section

namespace RustCore
open Aeneas Aeneas.Std Result

/-- `i64::unsigned_abs`: "Computes the absolute value of `self` without any wrapping or
    panicking." -/
def core.num.I64.unsigned_abs (x : Std.I64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat 64 x.val.natAbs⟩

/-- `i128::unsigned_abs`: "Computes the absolute value of `self` without any wrapping or
    panicking." -/
def core.num.I128.unsigned_abs (x : Std.I128) : Result Std.U128 :=
  ok ⟨BitVec.ofNat 128 x.val.natAbs⟩

/-- `i32::unsigned_abs`: "Computes the absolute value of `self` without any wrapping or
    panicking." -/
def core.num.I32.unsigned_abs (x : Std.I32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 x.val.natAbs⟩

/-- `u128::saturating_mul`: "Saturating integer multiplication. Computes `self * rhs`, saturating
    at the numeric bounds instead of overflowing." -/
def core.num.U128.saturating_mul (x y : Std.U128) : Result Std.U128 :=
  ok ((UScalar.tryMkOpt .U128 (x.val * y.val)).getD core.num.U128.MAX)

/-- `u16::saturating_mul`: "Saturating integer multiplication. Computes `self * rhs`, saturating
    at the numeric bounds instead of overflowing." -/
def core.num.U16.saturating_mul (x y : Std.U16) : Result Std.U16 :=
  ok ⟨BitVec.ofNat 16 (min (x.val * y.val) (2 ^ 16 - 1))⟩

/-- `i64::saturating_abs`: "Saturating absolute value. Computes `self.abs()`, returning `MAX` if
    `self == MIN` instead of overflowing." -/
def core.num.I64.saturating_abs (x : Std.I64) : Result Std.I64 :=
  ok ((IScalar.tryMkOpt .I64 (x.val.natAbs : Int)).getD core.num.I64.MAX)

/-- `u64::abs_diff`: "Computes the absolute difference between `self` and `other`." -/
def core.num.U64.abs_diff (x y : Std.U64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat 64 ((x.val : Int) - y.val).natAbs⟩

/-- `u128::abs_diff`: "Computes the absolute difference between `self` and `other`." -/
def core.num.U128.abs_diff (x y : Std.U128) : Result Std.U128 :=
  ok ⟨BitVec.ofNat 128 ((x.val : Int) - y.val).natAbs⟩

/-- `i128::abs_diff`: "Computes the absolute difference between `self` and `other`. This function
    always returns the correct answer without overflow or panics by returning an unsigned
    integer." -/
def core.num.I128.abs_diff (x y : Std.I128) : Result Std.U128 :=
  ok ⟨BitVec.ofNat 128 (x.val - y.val).natAbs⟩

/-- `i128::checked_shl`: "Checked shift left. Computes `self << rhs`, returning `None` if `rhs`
    is larger than or equal to the number of bits in `self`." The bits shifted out are lost: the
    check is on `rhs` only. -/
def core.num.I128.checked_shl (x : Std.I128) (s : Std.U32) : Result (Option Std.I128) :=
  ok (if s.val < 128 then some ⟨x.bv <<< s.val⟩ else none)

/-- `u128::checked_shl`: "Checked shift left. Computes `self << rhs`, returning `None` if `rhs`
    is larger than or equal to the number of bits in `self`." The bits shifted out are lost: the
    check is on `rhs` only. -/
def core.num.U128.checked_shl (x : Std.U128) (s : Std.U32) : Result (Option Std.U128) :=
  ok (if s.val < 128 then some ⟨x.bv <<< s.val⟩ else none)

/-- `u64::checked_shl`: "Checked shift left. Computes `self << rhs`, returning `None` if `rhs` is
    larger than or equal to the number of bits in `self`." The bits shifted out are lost: the
    check is on `rhs` only. -/
def core.num.U64.checked_shl (x : Std.U64) (rhs : Std.U32) : Result (Option Std.U64) :=
  if rhs.val < 64 then ok (some ⟨BitVec.ofNat 64 (x.val * 2 ^ rhs.val)⟩) else ok none

/-- `i128::checked_neg`: "Checked negation. Computes `-self`, returning `None` if
    `self == MIN`." -/
def core.num.I128.checked_neg (x : Std.I128) : Result (Option Std.I128) :=
  ok (IScalar.tryMkOpt .I128 (-x.val))

/-- `i64::signum`: "Returns a number representing sign of `self`: `0` if the number is zero, `1`
    if the number is positive, `-1` if the number is negative." -/
def core.num.I64.signum (x : Std.I64) : Result Std.I64 :=
  ok ⟨BitVec.ofInt 64 x.val.sign⟩

/-- `i128::checked_div_euclid`: "Checked Euclidean division. Computes `self.div_euclid(rhs)`,
    returning `None` if `rhs == 0` or the division results in overflow." `div_euclid` "computes
    the integer `q` such that `self = q * rhs + r`, with `r = self.rem_euclid(rhs)` and
    `0 <= r < abs(rhs)`"; Lean's `Int.ediv` is that division. -/
def core.num.I128.checked_div_euclid (a b : Std.I128) : Result (Option Std.I128) :=
  if b.val = 0 ∨ (a.val = -2 ^ 127 ∧ b.val = -1) then ok none
  else ok (some ⟨BitVec.ofInt 128 (Int.ediv a.val b.val)⟩)

/-- `i128::checked_rem_euclid`: "Checked Euclidean remainder. Computes `self.rem_euclid(rhs)`,
    returning `None` if `rhs == 0` or the division results in overflow." `rem_euclid` is the
    least nonnegative remainder; Lean's `Int.emod` is that remainder. -/
def core.num.I128.checked_rem_euclid (a b : Std.I128) : Result (Option Std.I128) :=
  if b.val = 0 ∨ (a.val = -2 ^ 127 ∧ b.val = -1) then ok none
  else ok (some ⟨BitVec.ofInt 128 (Int.emod a.val b.val)⟩)

/-- `u128::pow`: "Raises self to the power of `exp`, using exponentiation by squaring." With
    overflow checks on, an overflowing result panics: the model fails with `integerOverflow`. -/
def core.num.U128.pow (x : Std.U128) (e : Std.U32) : Result Std.U128 :=
  match UScalar.tryMkOpt .U128 (x.val ^ e.val) with
  | some y => ok y
  | none => fail .integerOverflow

/-- `u64::checked_pow`: "Checked exponentiation. Computes `self.pow(exp)`, returning `None` if
    overflow occurred." -/
def core.num.U64.checked_pow (b : Std.U64) (e : Std.U32) : Result (Option Std.U64) :=
  if b.val ^ e.val < 2 ^ 64 then ok (some ⟨BitVec.ofNat 64 (b.val ^ e.val)⟩) else ok none

/-- The number of indices `i < 64` at which bit `i` of `n` is set; the helper of
    `core.num.U64.count_ones`. -/
def ones64 (n : Nat) : Nat := ((List.range 64).filter (fun i => n.testBit i)).length

/-- `u64::count_ones`: "Returns the number of ones in the binary representation of `self`." -/
def core.num.U64.count_ones (x : Std.U64) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 (ones64 x.val)⟩

/-- `u8::is_ascii_digit`: "Checks if the value is an ASCII decimal digit: U+0030 '0' ..= U+0039
    '9'." -/
def core.num.U8.is_ascii_digit (x : Std.U8) : Result Bool :=
  ok (decide (48 ≤ x.val ∧ x.val ≤ 57))

/-- `u8::is_ascii_uppercase`: "Checks if the value is an ASCII uppercase character: U+0041 'A'
    ..= U+005A 'Z'." -/
def core.num.U8.is_ascii_uppercase (x : Std.U8) : Result Bool :=
  ok (decide (65 ≤ x.val ∧ x.val ≤ 90))

/-! ## Characterisation, for every input -/

/-- `i64::unsigned_abs` never fails and returns `|x|`. -/
theorem core.num.I64.unsigned_abs_val (x : Std.I64) :
    ∃ y, core.num.I64.unsigned_abs x = ok y ∧ y.val = x.val.natAbs := by
  have h1 := x.hmin
  have h2 := x.hmax
  simp only [IScalarTy.numBits] at h1 h2
  exact ⟨_, rfl, u64_val _ (by omega)⟩

/-- `i128::unsigned_abs` never fails and returns `|x|`. -/
theorem core.num.I128.unsigned_abs_val (x : Std.I128) :
    ∃ y, core.num.I128.unsigned_abs x = ok y ∧ y.val = x.val.natAbs := by
  have h1 := x.hmin
  have h2 := x.hmax
  simp only [IScalarTy.numBits] at h1 h2
  exact ⟨_, rfl, u128_val _ (by omega)⟩

/-- `i32::unsigned_abs` never fails and returns `|x|`. -/
theorem core.num.I32.unsigned_abs_val (x : Std.I32) :
    ∃ y, core.num.I32.unsigned_abs x = ok y ∧ y.val = x.val.natAbs := by
  have h1 := x.hmin
  have h2 := x.hmax
  simp only [IScalarTy.numBits] at h1 h2
  exact ⟨_, rfl, u32_val _ (by omega)⟩

/-- `u128::saturating_mul` never fails and returns `min (x * y) (2 ^ 128 - 1)`. -/
theorem core.num.U128.saturating_mul_val (x y : Std.U128) :
    ∃ z, core.num.U128.saturating_mul x y = ok z ∧ z.val = min (x.val * y.val) (2 ^ 128 - 1) := by
  refine ⟨_, rfl, ?_⟩
  by_cases h : x.val * y.val < 2 ^ 128
  · obtain ⟨w, hw, hv⟩ := tryMkOpt_u_some (ty := .U128) h
    rw [hw, Option.getD_some, hv]
    omega
  · rw [tryMkOpt_u_none (ty := .U128) h, Option.getD_none, u128_max_val]
    omega

/-- `u16::saturating_mul` never fails and returns `min (x * y) (2 ^ 16 - 1)`. -/
theorem core.num.U16.saturating_mul_val (x y : Std.U16) :
    ∃ z, core.num.U16.saturating_mul x y = ok z ∧ z.val = min (x.val * y.val) (2 ^ 16 - 1) :=
  ⟨_, rfl, u16_val _ (by omega)⟩

/-- `i64::saturating_abs` never fails and returns `min |x| (2 ^ 63 - 1)`. -/
theorem core.num.I64.saturating_abs_val (x : Std.I64) :
    ∃ z, core.num.I64.saturating_abs x = ok z ∧ z.val = min (x.val.natAbs : Int) (2 ^ 63 - 1) := by
  refine ⟨_, rfl, ?_⟩
  by_cases h : (x.val.natAbs : Int) < 2 ^ 63
  · obtain ⟨w, hw, hv⟩ := tryMkOpt_i_some (ty := .I64) (z := (x.val.natAbs : Int))
      (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
    rw [hw, Option.getD_some, hv]
    omega
  · rw [tryMkOpt_i_none (ty := .I64) (by simp only [IScalarTy.numBits]; omega), Option.getD_none,
      i64_max_val]
    omega

/-- `u64::abs_diff` never fails and returns `|x - y|`. -/
theorem core.num.U64.abs_diff_val (x y : Std.U64) :
    ∃ z, core.num.U64.abs_diff x y = ok z ∧ (z.val : Int) = |(x.val : Int) - y.val| := by
  have hx := x.hBounds
  have hy := y.hBounds
  simp only [UScalarTy.numBits] at hx hy
  refine ⟨_, rfl, ?_⟩
  rw [u64_val _ (by omega), Int.abs_eq_natAbs]

/-- `u128::abs_diff` never fails and returns `|x - y|`. -/
theorem core.num.U128.abs_diff_val (x y : Std.U128) :
    ∃ z, core.num.U128.abs_diff x y = ok z ∧ (z.val : Int) = |(x.val : Int) - y.val| := by
  have hx := x.hBounds
  have hy := y.hBounds
  simp only [UScalarTy.numBits] at hx hy
  refine ⟨_, rfl, ?_⟩
  rw [u128_val _ (by omega), Int.abs_eq_natAbs]

/-- `i128::abs_diff` never fails and returns `|x - y|` as an unsigned number. -/
theorem core.num.I128.abs_diff_val (x y : Std.I128) :
    ∃ z, core.num.I128.abs_diff x y = ok z ∧ (z.val : Int) = |x.val - y.val| := by
  have h1 := x.hmin
  have h2 := x.hmax
  have h3 := y.hmin
  have h4 := y.hmax
  simp only [IScalarTy.numBits] at h1 h2 h3 h4
  refine ⟨_, rfl, ?_⟩
  rw [u128_val _ (by omega), Int.abs_eq_natAbs]

/-- `u64::checked_shl` returns `None` exactly when `rhs ≥ 64`, otherwise `x * 2 ^ rhs` reduced
    modulo `2 ^ 64`. -/
theorem core.num.U64.checked_shl_val (x : Std.U64) (rhs : Std.U32) :
    (64 ≤ rhs.val → core.num.U64.checked_shl x rhs = ok none) ∧
    (rhs.val < 64 → ∃ y, core.num.U64.checked_shl x rhs = ok (some y) ∧
      y.val = x.val * 2 ^ rhs.val % 2 ^ 64) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold core.num.U64.checked_shl
    rw [ite_eq_right (by omega)]
  · unfold core.num.U64.checked_shl
    rw [ite_eq_left h]
    exact ⟨_, rfl, BitVec.toNat_ofNat _ _⟩

/-- `u128::checked_shl` returns `None` exactly when `rhs ≥ 128`, otherwise `x * 2 ^ rhs` reduced
    modulo `2 ^ 128`. -/
theorem core.num.U128.checked_shl_val (x : Std.U128) (s : Std.U32) :
    (128 ≤ s.val → core.num.U128.checked_shl x s = ok none) ∧
    (s.val < 128 → ∃ y, core.num.U128.checked_shl x s = ok (some y) ∧
      y.val = x.val * 2 ^ s.val % 2 ^ 128) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold core.num.U128.checked_shl
    rw [ite_eq_right (by omega)]
  · unfold core.num.U128.checked_shl
    rw [ite_eq_left h]
    refine ⟨_, rfl, ?_⟩
    show (x.bv <<< s.val).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl

/-- `i128::checked_shl` returns `None` exactly when `rhs ≥ 128`, otherwise `x * 2 ^ rhs` brought
    back into `[-2 ^ 127, 2 ^ 127)` modulo `2 ^ 128` (two's complement). -/
theorem core.num.I128.checked_shl_val (x : Std.I128) (s : Std.U32) :
    (128 ≤ s.val → core.num.I128.checked_shl x s = ok none) ∧
    (s.val < 128 → ∃ y, core.num.I128.checked_shl x s = ok (some y) ∧
      y.val = (x.val * 2 ^ s.val).bmod (2 ^ 128)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold core.num.I128.checked_shl
    rw [ite_eq_right (by omega)]
  · unfold core.num.I128.checked_shl
    rw [ite_eq_left h]
    refine ⟨_, rfl, ?_⟩
    show (x.bv <<< s.val).toInt = _
    rw [BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod, Int.shiftLeft_eq]
    rfl

/-- `i128::checked_neg` returns `None` exactly when `x = -2 ^ 127`, otherwise `-x`. -/
theorem core.num.I128.checked_neg_val (x : Std.I128) :
    (x.val = -2 ^ 127 → core.num.I128.checked_neg x = ok none) ∧
    (x.val ≠ -2 ^ 127 → ∃ y, core.num.I128.checked_neg x = ok (some y) ∧ y.val = -x.val) := by
  have h1 := x.hmin
  have h2 := x.hmax
  simp only [IScalarTy.numBits] at h1 h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold core.num.I128.checked_neg
    rw [tryMkOpt_i_none (by simp only [IScalarTy.numBits]; omega)]
  · obtain ⟨w, hw, hv⟩ := tryMkOpt_i_some (ty := .I128) (z := -x.val)
      (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
    unfold core.num.I128.checked_neg
    rw [hw]
    exact ⟨w, rfl, hv⟩

/-- `i64::signum` never fails and returns the sign of `x` (`-1`, `0` or `1`). -/
theorem core.num.I64.signum_val (x : Std.I64) :
    ∃ y, core.num.I64.signum x = ok y ∧ y.val = x.val.sign := by
  refine ⟨_, rfl, i64_val _ ?_ ?_⟩ <;>
  · rcases Int.sign_trichotomy x.val with h | h | h <;> rw [h] <;> norm_num

/-- The Euclidean quotient of two `i128` with a nonzero divisor, other than `-2 ^ 127` by `-1`,
    is an `i128`. -/
theorem ediv_mem_i128 (a b : Int) (ha1 : -2 ^ 127 ≤ a) (ha2 : a < 2 ^ 127) (hb : b ≠ 0)
    (hx : ¬(a = -2 ^ 127 ∧ b = -1)) : -2 ^ 127 ≤ a / b ∧ a / b < 2 ^ 127 := by
  have e := Int.mul_ediv_add_emod a b
  have r0 := Int.emod_nonneg a hb
  have r1 := Int.emod_lt a hb
  have hq := Int.natAbs_ediv_le_natAbs a b
  generalize a / b = q at e hq ⊢
  generalize a % b = r at e r0 r1
  by_cases hb1 : b = -1
  · subst hb1
    have ha : a ≠ -2 ^ 127 := fun h => hx ⟨h, rfl⟩
    omega
  · refine ⟨by omega, ?_⟩
    by_contra hc
    have hq2 : q = 2 ^ 127 := by omega
    subst hq2
    omega

/-- `i128::checked_div_euclid` returns `None` exactly when `b = 0` or `(a, b) = (-2 ^ 127, -1)`;
    otherwise `q` with `a = q * b + r` and `0 ≤ r < |b|`. -/
theorem core.num.I128.checked_div_euclid_val (a b : Std.I128) :
    (b.val = 0 ∨ (a.val = -2 ^ 127 ∧ b.val = -1) →
      core.num.I128.checked_div_euclid a b = ok none) ∧
    (¬(b.val = 0 ∨ (a.val = -2 ^ 127 ∧ b.val = -1)) →
      ∃ q, core.num.I128.checked_div_euclid a b = ok (some q) ∧
        a.val = q.val * b.val + a.val % b.val ∧ 0 ≤ a.val % b.val ∧
        a.val % b.val < |b.val|) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold core.num.I128.checked_div_euclid
    rw [ite_eq_left h]
  · unfold core.num.I128.checked_div_euclid
    rw [ite_eq_right h]
    have h1 := a.hmin
    have h2 := a.hmax
    simp only [IScalarTy.numBits] at h1 h2
    have hb : b.val ≠ 0 := fun e => h (Or.inl e)
    have hx : ¬(a.val = -2 ^ 127 ∧ b.val = -1) := fun e => h (Or.inr e)
    have hm := ediv_mem_i128 a.val b.val (by omega) (by omega) hb hx
    have hd : Int.ediv a.val b.val = a.val / b.val := rfl
    refine ⟨_, rfl, ?_⟩
    rw [hd, i128_val _ hm.1 hm.2]
    refine ⟨?_, Int.emod_nonneg _ hb, Int.emod_lt_abs _ hb⟩
    have e := Int.mul_ediv_add_emod a.val b.val
    linarith

/-- `i128::checked_rem_euclid` returns `None` exactly when `b = 0` or `(a, b) = (-2 ^ 127, -1)`;
    otherwise the remainder `r` with `0 ≤ r < |b|` and `b ∣ a - r`. -/
theorem core.num.I128.checked_rem_euclid_val (a b : Std.I128) :
    (b.val = 0 ∨ (a.val = -2 ^ 127 ∧ b.val = -1) →
      core.num.I128.checked_rem_euclid a b = ok none) ∧
    (¬(b.val = 0 ∨ (a.val = -2 ^ 127 ∧ b.val = -1)) →
      ∃ r, core.num.I128.checked_rem_euclid a b = ok (some r) ∧
        0 ≤ r.val ∧ r.val < |b.val| ∧ b.val ∣ a.val - r.val) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold core.num.I128.checked_rem_euclid
    rw [ite_eq_left h]
  · unfold core.num.I128.checked_rem_euclid
    rw [ite_eq_right h]
    have hb : b.val ≠ 0 := fun e => h (Or.inl e)
    have h3 := b.hmin
    have h4 := b.hmax
    simp only [IScalarTy.numBits] at h3 h4
    have r0 := Int.emod_nonneg a.val hb
    have r1 := Int.emod_lt a.val hb
    have hd : Int.emod a.val b.val = a.val % b.val := rfl
    refine ⟨_, rfl, ?_⟩
    rw [hd, i128_val _ (by omega) (by omega)]
    refine ⟨r0, Int.emod_lt_abs _ hb, ⟨a.val / b.val, ?_⟩⟩
    have e := Int.mul_ediv_add_emod a.val b.val
    linarith

/-- `u128::pow` returns `x ^ e` when it is below `2 ^ 128` and fails with `integerOverflow`
    otherwise (the panic of an overflow with overflow checks on). -/
theorem core.num.U128.pow_val (x : Std.U128) (e : Std.U32) :
    (x.val ^ e.val < 2 ^ 128 → ∃ y, core.num.U128.pow x e = ok y ∧ y.val = x.val ^ e.val) ∧
    (2 ^ 128 ≤ x.val ^ e.val → core.num.U128.pow x e = fail .integerOverflow) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw, hv⟩ := tryMkOpt_u_some (ty := .U128) h
    unfold core.num.U128.pow
    rw [hw]
    exact ⟨w, rfl, hv⟩
  · unfold core.num.U128.pow
    rw [tryMkOpt_u_none (ty := .U128) (by simp only [UScalarTy.numBits]; omega)]

/-- `u64::checked_pow` returns `None` exactly when `b ^ e ≥ 2 ^ 64`, otherwise `b ^ e`. -/
theorem core.num.U64.checked_pow_val (b : Std.U64) (e : Std.U32) :
    (2 ^ 64 ≤ b.val ^ e.val → core.num.U64.checked_pow b e = ok none) ∧
    (b.val ^ e.val < 2 ^ 64 → ∃ y, core.num.U64.checked_pow b e = ok (some y) ∧
      y.val = b.val ^ e.val) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold core.num.U64.checked_pow
    rw [ite_eq_right (by omega)]
  · unfold core.num.U64.checked_pow
    rw [ite_eq_left h]
    exact ⟨_, rfl, u64_val _ h⟩

/-- `u64::count_ones` never fails and returns the number of indices `i < 64` at which bit `i` of
    `x` is one, the binary digits of a `u64` being its bits 0 to 63. -/
theorem core.num.U64.count_ones_val (x : Std.U64) :
    ∃ y, core.num.U64.count_ones x = ok y ∧
      y.val = ((List.range 64).filter (fun i => x.val.testBit i)).length := by
  have := List.length_filter_le (fun i => x.val.testBit i) (List.range 64)
  simp only [List.length_range] at this
  exact ⟨_, rfl, u32_val _ (by simp only [ones64]; omega)⟩

/-- `u8::is_ascii_digit` returns whether `x` is the code of `'0'` to `'9'`. -/
theorem core.num.U8.is_ascii_digit_val (x : Std.U8) :
    core.num.U8.is_ascii_digit x = ok (decide ('0'.toNat ≤ x.val ∧ x.val ≤ '9'.toNat)) := rfl

/-- `u8::is_ascii_uppercase` returns whether `x` is the code of `'A'` to `'Z'`. -/
theorem core.num.U8.is_ascii_uppercase_val (x : Std.U8) :
    core.num.U8.is_ascii_uppercase x = ok (decide ('A'.toNat ≤ x.val ∧ x.val ≤ 'Z'.toNat)) := rfl

/-! ## The other spellings found in the extractions, equal to the models above -/

/-- `u128::saturating_mul` written with `min`: the product, capped at `u128::MAX`. -/
theorem core.num.U128.saturating_mul_eq_min (x y : Std.U128) :
    core.num.U128.saturating_mul x y =
      ok ⟨BitVec.ofNat 128 (min (x.val * y.val) (2 ^ 128 - 1))⟩ := by
  obtain ⟨z, hz, hv⟩ := core.num.U128.saturating_mul_val x y
  have e : (⟨BitVec.ofNat 128 (min (x.val * y.val) (2 ^ 128 - 1))⟩ : Std.U128) = z :=
    UScalar.eq_of_val_eq (by rw [hv, u128_val _ (by omega)])
  rw [hz, e]

/-- `u64::checked_shl` written with the bit-vector shift: `x << s` when `s < 64`, `None`
    otherwise. -/
theorem core.num.U64.checked_shl_eq_shift (x : Std.U64) (s : Std.U32) :
    core.num.U64.checked_shl x s = if s.val < 64 then ok (some ⟨x.bv <<< s.val⟩) else ok none := by
  unfold core.num.U64.checked_shl
  by_cases h : s.val < 64
  · have e : (⟨BitVec.ofNat 64 (x.val * 2 ^ s.val)⟩ : Std.U64) = ⟨x.bv <<< s.val⟩ := by
      apply UScalar.eq_of_val_eq
      show (BitVec.ofNat 64 (x.val * 2 ^ s.val)).toNat = (x.bv <<< s.val).toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rfl
    rw [ite_eq_left h, ite_eq_left h, e]
  · rw [ite_eq_right h, ite_eq_right h]

end RustCore
