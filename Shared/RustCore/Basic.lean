/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Aeneas

/-!
# Scalar facts used by the shared models of Rust `core`

The value of a machine integer built from a bit vector, when the number is in the range of the
type. These lemmas serve the characterisation theorems of `Shared/RustCore/*`; they are about the
Aeneas scalar library only and state nothing about the engine.
-/

@[expose] public section

namespace RustCore
open Aeneas Aeneas.Std

/-- An unsigned machine integer built with `BitVec.ofNat` from a number below `2 ^ bits` has that
    number as value. -/
theorem uval_ofNat {ty : UScalarTy} (n : Nat) (h : n < 2 ^ ty.numBits) :
    (⟨BitVec.ofNat ty.numBits n⟩ : UScalar ty).val = n := by
  show (BitVec.ofNat ty.numBits n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- A signed machine integer built with `BitVec.ofInt` from a number in `[-2 ^ (bits - 1),
    2 ^ (bits - 1))` has that number as value. -/
theorem ival_ofInt {ty : IScalarTy} (z : Int) (h1 : -2 ^ (ty.numBits - 1) ≤ z)
    (h2 : z < 2 ^ (ty.numBits - 1)) :
    (⟨BitVec.ofInt ty.numBits z⟩ : IScalar ty).val = z := by
  show (BitVec.ofInt ty.numBits z).toInt = z
  rw [BitVec.toInt_ofInt]
  have hb : 0 < ty.numBits := by cases ty <;> simp [IScalarTy.numBits]
  have hp : (2 : Nat) ^ ty.numBits = 2 * 2 ^ (ty.numBits - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  apply Int.bmod_eq_of_le
  · rw [hp]
    push_cast
    omega
  · rw [hp]
    push_cast
    omega

/-- A signed machine integer built with `BitVec.ofNat` from a natural number below
    `2 ^ (bits - 1)` has that number as value. -/
theorem ival_ofNat {ty : IScalarTy} (n : Nat) (h : n < 2 ^ (ty.numBits - 1)) :
    (⟨BitVec.ofNat ty.numBits n⟩ : IScalar ty).val = n := by
  show (BitVec.ofNat ty.numBits n).toInt = n
  rw [BitVec.toInt_ofNat']
  have h' : (n : Int) < (2 : Int) ^ (ty.numBits - 1) := by exact_mod_cast h
  have hb : 0 < ty.numBits := by cases ty <;> simp [IScalarTy.numBits]
  have hp : (2 : Nat) ^ ty.numBits = 2 * 2 ^ (ty.numBits - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  apply Int.bmod_eq_of_le
  · rw [hp]
    push_cast
    omega
  · rw [hp]
    push_cast
    omega

/-- `UScalar.tryMkOpt` on a number in range: the machine integer with that value. -/
theorem tryMkOpt_u_some {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    ∃ y, UScalar.tryMkOpt ty n = some y ∧ y.val = n := by
  unfold UScalar.tryMkOpt
  split
  · exact ⟨_, rfl, UScalar.ofNatCore_val_eq _⟩
  · rename_i hc
    exact absurd (by simp only [UScalar.check_bounds, decide_eq_true_eq]; exact h) hc

/-- `UScalar.tryMkOpt` on a number out of range: `none`. -/
theorem tryMkOpt_u_none {ty : UScalarTy} {n : Nat} (h : ¬n < 2 ^ ty.numBits) :
    UScalar.tryMkOpt ty n = none := by
  unfold UScalar.tryMkOpt
  split
  · rename_i hc
    simp only [UScalar.check_bounds, decide_eq_true_eq] at hc
    exact absurd hc h
  · rfl

/-- `IScalar.tryMkOpt` on a number in range: the machine integer with that value. -/
theorem tryMkOpt_i_some {ty : IScalarTy} {z : Int} (h1 : -2 ^ (ty.numBits - 1) ≤ z)
    (h2 : z < 2 ^ (ty.numBits - 1)) :
    ∃ y, IScalar.tryMkOpt ty z = some y ∧ y.val = z := by
  unfold IScalar.tryMkOpt
  split
  · exact ⟨_, rfl, IScalar.ofInt_val_eq _⟩
  · rename_i hc
    exact absurd (by simp only [IScalar.check_bounds, decide_eq_true_eq]; exact ⟨h1, h2⟩) hc

/-- `IScalar.tryMkOpt` on a number out of range: `none`. -/
theorem tryMkOpt_i_none {ty : IScalarTy} {z : Int}
    (h : ¬(-2 ^ (ty.numBits - 1) ≤ z ∧ z < 2 ^ (ty.numBits - 1))) :
    IScalar.tryMkOpt ty z = none := by
  unfold IScalar.tryMkOpt
  split
  · rename_i hc
    simp only [IScalar.check_bounds, decide_eq_true_eq] at hc
    exact absurd hc h
  · rfl

/-- The value of a `u64` built with `BitVec.ofNat 64` from a number below `2 ^ 64`. -/
theorem u64_val (n : Nat) (h : n < 2 ^ 64) : (⟨BitVec.ofNat 64 n⟩ : Std.U64).val = n :=
  uval_ofNat (ty := .U64) n h

/-- The value of a `u128` built with `BitVec.ofNat 128` from a number below `2 ^ 128`. -/
theorem u128_val (n : Nat) (h : n < 2 ^ 128) : (⟨BitVec.ofNat 128 n⟩ : Std.U128).val = n :=
  uval_ofNat (ty := .U128) n h

/-- The value of a `u32` built with `BitVec.ofNat 32` from a number below `2 ^ 32`. -/
theorem u32_val (n : Nat) (h : n < 2 ^ 32) : (⟨BitVec.ofNat 32 n⟩ : Std.U32).val = n :=
  uval_ofNat (ty := .U32) n h

/-- The value of a `u16` built with `BitVec.ofNat 16` from a number below `2 ^ 16`. -/
theorem u16_val (n : Nat) (h : n < 2 ^ 16) : (⟨BitVec.ofNat 16 n⟩ : Std.U16).val = n :=
  uval_ofNat (ty := .U16) n h

/-- The value of an `i64` built with `BitVec.ofInt 64` from a number in `[-2 ^ 63, 2 ^ 63)`. -/
theorem i64_val (z : Int) (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) :
    (⟨BitVec.ofInt 64 z⟩ : Std.I64).val = z :=
  ival_ofInt (ty := .I64) z h1 h2

/-- The value of an `i128` built with `BitVec.ofInt 128` from a number in
    `[-2 ^ 127, 2 ^ 127)`. -/
theorem i128_val (z : Int) (h1 : -2 ^ 127 ≤ z) (h2 : z < 2 ^ 127) :
    (⟨BitVec.ofInt 128 z⟩ : Std.I128).val = z :=
  ival_ofInt (ty := .I128) z h1 h2

/-- The value of an `i16` built with `BitVec.ofInt 16` from a number in `[-2 ^ 15, 2 ^ 15)`. -/
theorem i16_val (z : Int) (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) :
    (⟨BitVec.ofInt 16 z⟩ : Std.I16).val = z :=
  ival_ofInt (ty := .I16) z h1 h2

/-- The value of an `i64` built with `BitVec.ofNat 64` from a natural number below `2 ^ 63`. -/
theorem i64_val_nat (n : Nat) (h : n < 2 ^ 63) : (⟨BitVec.ofNat 64 n⟩ : Std.I64).val = n :=
  ival_ofNat (ty := .I64) n h

/-- `u128::MAX` is `2 ^ 128 - 1`. -/
theorem u128_max_val : core.num.U128.MAX.val = 2 ^ 128 - 1 := by
  simp only [core.num.U128.MAX, UScalar.ofNat, UScalar.ofNatCore_val_eq, U128.rMax]
  norm_num

/-- `i64::MAX` is `2 ^ 63 - 1`. -/
theorem i64_max_val : core.num.I64.MAX.val = 2 ^ 63 - 1 := by
  simp only [core.num.I64.MAX, IScalar.ofInt, IScalar.ofInt_val_eq, I64.rMax]
  norm_num

end RustCore
