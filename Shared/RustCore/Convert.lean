/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Shared.RustCore.Basic

/-!
# Shared models of the integer conversions of Rust `core::convert`

The `From` and `TryFrom` implementations between integer types that the program calls. Rust
documents every `TryFrom` between integers the same way: "Try to create the target number type
from a source number type. This returns an error if the source value is outside of the range of
the target type." Each characterisation theorem below states that the conversion returns `Ok`
exactly on the range of the target type, with the same mathematical value, and `Err` everywhere
else; the lossless `From` conversions never fail and keep the value.
-/

@[expose] public section

namespace RustCore

open Aeneas Aeneas.Std Result

/-- `impl From<u64> for i128`: "Converts `u64` to `i128` losslessly." -/
def I128.Insts.CoreConvertFromU64.from (x : Std.U64) : Result Std.I128 :=
  ok (UScalar.hcast .I128 x)

/-- `impl From<u16> for i64`: "Converts `u16` to `i64` losslessly." -/
def I64.Insts.CoreConvertFromU16.from (x : Std.U16) : Result Std.I64 :=
  ok (UScalar.hcast .I64 x)

/-- `impl TryFrom<i128> for i16`. -/
def I16.Insts.CoreConvertTryFromI128TryFromIntError.try_from (x : Std.I128) :
    Result (core.result.Result Std.I16 core.num.error.TryFromIntError) :=
  if -2 ^ 15 ≤ x.val ∧ x.val ≤ 2 ^ 15 - 1 then ok (.Ok ⟨BitVec.ofInt 16 x.val⟩) else ok (.Err ())

/-- `impl TryFrom<i128> for i64`. -/
def I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from (x : Std.I128) :
    Result (core.result.Result Std.I64 core.num.error.TryFromIntError) :=
  match IScalar.tryMkOpt .I64 x.val with
  | some y => ok (.Ok y)
  | none => ok (.Err ())

/-- `impl TryFrom<u128> for i64`. -/
def I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from (x : Std.U128) :
    Result (core.result.Result Std.I64 core.num.error.TryFromIntError) :=
  if x.val < 2 ^ 63 then ok (.Ok ⟨BitVec.ofNat 64 x.val⟩) else ok (.Err ())

/-- `impl TryFrom<u64> for i64`. -/
def I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.I64 core.num.error.TryFromIntError) :=
  if x.val < 2 ^ 63 then ok (.Ok ⟨BitVec.ofNat 64 x.val⟩) else ok (.Err ())

/-- `impl TryFrom<i128> for u128`. -/
def U128.Insts.CoreConvertTryFromI128TryFromIntError.try_from (x : Std.I128) :
    Result (core.result.Result Std.U128 core.num.error.TryFromIntError) :=
  if 0 ≤ x.val then ok (.Ok ⟨BitVec.ofNat 128 x.val.toNat⟩) else ok (.Err ())

/-- `impl TryFrom<u128> for u16`, the Aeneas library's generic unsigned narrowing. -/
def U16.Insts.CoreConvertTryFromU128TryFromIntError.try_from (x : Std.U128) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 x

/-- `impl TryFrom<u64> for u16`, the Aeneas library's generic unsigned narrowing. -/
def U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 x

/-- `impl TryFrom<i64> for u32`. -/
def U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from (x : Std.I64) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  if 0 ≤ x.val ∧ x.val ≤ 2 ^ 32 - 1 then ok (.Ok ⟨BitVec.ofNat 32 x.val.toNat⟩) else ok (.Err ())

/-- `impl TryFrom<i128> for u64`. -/
def U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from (x : Std.I128) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  if 0 ≤ x.val ∧ x.val ≤ 2 ^ 64 - 1 then ok (.Ok ⟨BitVec.ofNat 64 x.val.toNat⟩) else ok (.Err ())

/-- `impl TryFrom<u128> for u64`, the Aeneas library's generic unsigned narrowing. -/
def U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from (x : Std.U128) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 x

/-- `impl<T, U: From<T>> Into<U> for T` passed as a closure: `into` "calls `U::from(self)`", so
    calling it applies the `from` function it carries. -/
def P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once {T : Type _} {U : Type _}
    (_FromInst : core.convert.From U T) : (T → Result U) → T → Result U :=
  fun f x => f x

/-! ## Characterisation, for every input -/

theorem I128.Insts.CoreConvertFromU64.from_val (x : Std.U64) :
    ∃ y, I128.Insts.CoreConvertFromU64.from x = ok y ∧ y.val = x.val := by
  refine ⟨_, rfl, ?_⟩
  have h := x.hBounds
  simp only [UScalarTy.numBits] at h
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem I64.Insts.CoreConvertFromU16.from_val (x : Std.U16) :
    ∃ y, I64.Insts.CoreConvertFromU16.from x = ok y ∧ y.val = x.val := by
  refine ⟨_, rfl, ?_⟩
  have h := x.hBounds
  simp only [UScalarTy.numBits] at h
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem I16.Insts.CoreConvertTryFromI128TryFromIntError.try_from_val (x : Std.I128) :
    (-2 ^ 15 ≤ x.val ∧ x.val < 2 ^ 15 → ∃ y,
      I16.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val) ∧
    (¬(-2 ^ 15 ≤ x.val ∧ x.val < 2 ^ 15) →
      I16.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold I16.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [ite_eq_left (by omega)]
    exact ⟨_, rfl, i16_val _ h.1 h.2⟩
  · unfold I16.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [ite_eq_right (by omega)]

theorem I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from_val (x : Std.I128) :
    (-2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 → ∃ y,
      I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val) ∧
    (¬(-2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63) →
      I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw, hv⟩ := tryMkOpt_i_some (ty := .I64) (z := x.val)
      (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
    unfold I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [hw]
    exact ⟨w, rfl, hv⟩
  · unfold I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [tryMkOpt_i_none (by simp only [IScalarTy.numBits]; omega)]

theorem I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from_val (x : Std.U128) :
    (x.val < 2 ^ 63 → ∃ y,
      I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val) ∧
    (2 ^ 63 ≤ x.val →
      I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
    rw [ite_eq_left h]
    exact ⟨_, rfl, i64_val_nat _ h⟩
  · unfold I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
    rw [ite_eq_right (by omega)]

theorem I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from_val (x : Std.U64) :
    (x.val < 2 ^ 63 → ∃ y,
      I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val) ∧
    (2 ^ 63 ≤ x.val →
      I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from
    rw [ite_eq_left h]
    exact ⟨_, rfl, i64_val_nat _ h⟩
  · unfold I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from
    rw [ite_eq_right (by omega)]

theorem U128.Insts.CoreConvertTryFromI128TryFromIntError.try_from_val (x : Std.I128) :
    (0 ≤ x.val → ∃ y, U128.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Ok y) ∧
      (y.val : Int) = x.val) ∧
    (x.val < 0 → U128.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Err ())) := by
  have h2 := x.hmax
  simp only [IScalarTy.numBits] at h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold U128.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [ite_eq_left h]
    refine ⟨_, rfl, ?_⟩
    rw [u128_val _ (by omega)]
    exact Int.toNat_of_nonneg h
  · unfold U128.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [ite_eq_right (by omega)]

theorem U16.Insts.CoreConvertTryFromU128TryFromIntError.try_from_val (x : Std.U128) :
    (x.val < 2 ^ 16 → ∃ y,
      U16.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val) ∧
    (2 ^ 16 ≤ x.val →
      U16.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold U16.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar
    rw [ite_eq_left (by rw [UScalar.max_def]; simp only [UScalarTy.numBits]; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    omega
  · unfold U16.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar
    rw [ite_eq_right (by rw [UScalar.max_def]; simp only [UScalarTy.numBits]; omega)]

theorem U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from_val (x : Std.U64) :
    (x.val < 2 ^ 16 → ∃ y,
      U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val) ∧
    (2 ^ 16 ≤ x.val →
      U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
    rw [ite_eq_left (by rw [UScalar.max_def]; simp only [UScalarTy.numBits]; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    omega
  · unfold U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
    rw [ite_eq_right (by rw [UScalar.max_def]; simp only [UScalarTy.numBits]; omega)]

theorem U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from_val (x : Std.I64) :
    (0 ≤ x.val ∧ x.val < 2 ^ 32 → ∃ y,
      U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from x = ok (.Ok y) ∧
        (y.val : Int) = x.val) ∧
    (¬(0 ≤ x.val ∧ x.val < 2 ^ 32) →
      U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from
    rw [ite_eq_left (by omega)]
    refine ⟨_, rfl, ?_⟩
    rw [u32_val _ (by omega)]
    exact Int.toNat_of_nonneg h.1
  · unfold U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from
    rw [ite_eq_right (by omega)]

theorem U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from_val (x : Std.I128) :
    (0 ≤ x.val ∧ x.val < 2 ^ 64 → ∃ y,
      U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Ok y) ∧
        (y.val : Int) = x.val) ∧
    (¬(0 ≤ x.val ∧ x.val < 2 ^ 64) →
      U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [ite_eq_left (by omega)]
    refine ⟨_, rfl, ?_⟩
    rw [u64_val _ (by omega)]
    exact Int.toNat_of_nonneg h.1
  · unfold U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [ite_eq_right (by omega)]

theorem U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from_val (x : Std.U128) :
    (x.val < 2 ^ 64 → ∃ y,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val) ∧
    (2 ^ 64 ≤ x.val →
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Err ())) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar
    rw [ite_eq_left (by rw [UScalar.max_def]; simp only [UScalarTy.numBits]; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    omega
  · unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar
    rw [ite_eq_right (by rw [UScalar.max_def]; simp only [UScalarTy.numBits]; omega)]

theorem P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once_eq {T : Type _} {U : Type _}
    (inst : core.convert.From U T) (f : T → Result U) (x : T) :
    P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once inst f x = f x := rfl

/-! ## The other spellings found in the extractions, equal to the models above -/

theorem I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from_eq_match (x : Std.U128) :
    I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x =
      match IScalar.tryMkOpt .I64 (x.val : Int) with
      | some y => ok (.Ok y)
      | none => ok (.Err ()) := by
  unfold I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  by_cases h : x.val < 2 ^ 63
  · rw [ite_eq_left h]
    obtain ⟨w, hw, hv⟩ := tryMkOpt_i_some (ty := .I64) (z := (x.val : Int))
      (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
    have hw' : (⟨BitVec.ofNat 64 x.val⟩ : Std.I64) = w :=
      IScalar.eq_of_val_eq (by rw [hv, i64_val_nat _ h])
    rw [hw, hw']
  · rw [ite_eq_right h, tryMkOpt_i_none (by simp only [IScalarTy.numBits]; omega)]

theorem I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from_eq_match (x : Std.U64) :
    I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from x =
      match IScalar.tryMkOpt .I64 (x.val : Int) with
      | some y => ok (.Ok y)
      | none => ok (.Err ()) := by
  unfold I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  by_cases h : x.val < 2 ^ 63
  · rw [ite_eq_left h]
    obtain ⟨w, hw, hv⟩ := tryMkOpt_i_some (ty := .I64) (z := (x.val : Int))
      (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
    have hw' : (⟨BitVec.ofNat 64 x.val⟩ : Std.I64) = w :=
      IScalar.eq_of_val_eq (by rw [hv, i64_val_nat _ h])
    rw [hw, hw']
  · rw [ite_eq_right h, tryMkOpt_i_none (by simp only [IScalarTy.numBits]; omega)]

theorem U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from_eq_dite (x : Std.I64) :
    U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from x =
      if h : 0 ≤ x.val ∧ x.val < 2 ^ 32 then
        ok (.Ok (UScalar.ofNatCore x.val.toNat (by simp only [UScalarTy.numBits]; omega)))
      else ok (.Err ()) := by
  unfold U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from
  by_cases h : 0 ≤ x.val ∧ x.val < 2 ^ 32
  · have e : (⟨BitVec.ofNat 32 x.val.toNat⟩ : Std.U32) =
        UScalar.ofNatCore x.val.toNat (by simp only [UScalarTy.numBits]; omega) :=
      UScalar.eq_of_val_eq (by rw [u32_val _ (by omega), UScalar.ofNatCore_val_eq])
    rw [ite_eq_left (by omega), dite_eq_left h, e]
  · rw [ite_eq_right (by omega), dite_eq_right h]

theorem U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from_eq_dite (x : Std.I128) :
    U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from x =
      if h : 0 ≤ x.val ∧ x.val < 2 ^ 64 then
        ok (.Ok (UScalar.ofNatCore x.val.toNat (by simp only [UScalarTy.numBits]; omega)))
      else ok (.Err ()) := by
  unfold U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  by_cases h : 0 ≤ x.val ∧ x.val < 2 ^ 64
  · have e : (⟨BitVec.ofNat 64 x.val.toNat⟩ : Std.U64) =
        UScalar.ofNatCore x.val.toNat (by simp only [UScalarTy.numBits]; omega) :=
      UScalar.eq_of_val_eq (by rw [u64_val _ (by omega), UScalar.ofNatCore_val_eq])
    rw [ite_eq_left (by omega), dite_eq_left h, e]
  · rw [ite_eq_right (by omega), dite_eq_right h]

end RustCore
