/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Shared.RustCore.Num
import Shared.RustCore.Convert

/-!
# Comparison of the shared models of Rust `core` with the Rust standard library

Reads the vectors written by `tests/rustcore/gen.rs` (one call of a Rust integer function per
line, with the result the standard library returned) and evaluates the shared model of
`Shared/RustCore` on the same inputs. Prints every line where the two results differ, then one
summary line; exits with code 1 when a line differs or names a function without a model here, or
when the file has no line.

Run from the repository root:
`lake env lean --run tests/rustcore/Compare.lean tests/rustcore/vectors.tsv`.

The comparison covers the integer functions; the models that take closures or instances
(`Option`, `Result`, comparisons, iterators) are compared by `tests/rustcore/CompareAdt.lean`.
-/

open Aeneas Aeneas.Std

namespace RustCoreCompare

/-- The text the generator prints for a result: the value of `ok`, `panic` for a failure. -/
def showRes {α : Type} (f : α → String) (r : Result α) : String :=
  match r.match with
  | .ok a => f a
  | .vis _ _ => "panic"
  | .div => "div"

/-- An unsigned result. -/
def okU {ty : UScalarTy} (r : Result (UScalar ty)) : String :=
  showRes (fun v => s!"ok {v.val}") r

/-- A signed result. -/
def okI {ty : IScalarTy} (r : Result (IScalar ty)) : String :=
  showRes (fun v => s!"ok {v.val}") r

/-- A boolean result. -/
def okB (r : Result Bool) : String :=
  showRes (fun b => s!"ok {b}") r

/-- An optional unsigned result. -/
def optU {ty : UScalarTy} (r : Result (Option (UScalar ty))) : String :=
  showRes (fun o => match o with
    | some v => s!"some {v.val}"
    | none => "none") r

/-- An optional signed result. -/
def optI {ty : IScalarTy} (r : Result (Option (IScalar ty))) : String :=
  showRes (fun o => match o with
    | some v => s!"some {v.val}"
    | none => "none") r

/-- The result of an unsigned `try_from`. -/
def convU {ty : UScalarTy}
    (r : Result (core.result.Result (UScalar ty) core.num.error.TryFromIntError)) : String :=
  showRes (fun o => match o with
    | .Ok v => s!"ok {v.val}"
    | .Err _ => "err") r

/-- The result of a signed `try_from`. -/
def convI {ty : IScalarTy}
    (r : Result (core.result.Result (IScalar ty) core.num.error.TryFromIntError)) : String :=
  showRes (fun o => match o with
    | .Ok v => s!"ok {v.val}"
    | .Err _ => "err") r

/-- The unsigned scalar of `bits` bits with the printed value. -/
def u (ty : UScalarTy) (s : String) : UScalar ty := ⟨BitVec.ofNat ty.numBits s.toNat!⟩

/-- The signed scalar with the printed value. -/
def i (ty : IScalarTy) (s : String) : IScalar ty := ⟨BitVec.ofInt ty.numBits s.toInt!⟩

/-- The shared model's result on the inputs of a line, or `none` for an unknown function. -/
def model (f : String) (a : Array String) : Option String :=
  let a0 := a.getD 0 ""
  let a1 := a.getD 1 ""
  match f with
  | "i64.unsigned_abs" => some (okU (RustCore.core.num.I64.unsigned_abs (i .I64 a0)))
  | "i128.unsigned_abs" => some (okU (RustCore.core.num.I128.unsigned_abs (i .I128 a0)))
  | "i32.unsigned_abs" => some (okU (RustCore.core.num.I32.unsigned_abs (i .I32 a0)))
  | "i64.saturating_abs" => some (okI (RustCore.core.num.I64.saturating_abs (i .I64 a0)))
  | "i64.signum" => some (okI (RustCore.core.num.I64.signum (i .I64 a0)))
  | "i128.checked_neg" => some (optI (RustCore.core.num.I128.checked_neg (i .I128 a0)))
  | "u64.count_ones" => some (okU (RustCore.core.num.U64.count_ones (u .U64 a0)))
  | "u8.is_ascii_digit" => some (okB (RustCore.core.num.U8.is_ascii_digit (u .U8 a0)))
  | "u8.is_ascii_uppercase" => some (okB (RustCore.core.num.U8.is_ascii_uppercase (u .U8 a0)))
  | "u64.abs_diff" => some (okU (RustCore.core.num.U64.abs_diff (u .U64 a0) (u .U64 a1)))
  | "u128.abs_diff" => some (okU (RustCore.core.num.U128.abs_diff (u .U128 a0) (u .U128 a1)))
  | "i128.abs_diff" => some (okU (RustCore.core.num.I128.abs_diff (i .I128 a0) (i .I128 a1)))
  | "u128.saturating_mul" =>
    some (okU (RustCore.core.num.U128.saturating_mul (u .U128 a0) (u .U128 a1)))
  | "u16.saturating_mul" =>
    some (okU (RustCore.core.num.U16.saturating_mul (u .U16 a0) (u .U16 a1)))
  | "i128.checked_div_euclid" =>
    some (optI (RustCore.core.num.I128.checked_div_euclid (i .I128 a0) (i .I128 a1)))
  | "i128.checked_rem_euclid" =>
    some (optI (RustCore.core.num.I128.checked_rem_euclid (i .I128 a0) (i .I128 a1)))
  | "u64.checked_shl" => some (optU (RustCore.core.num.U64.checked_shl (u .U64 a0) (u .U32 a1)))
  | "u128.checked_shl" =>
    some (optU (RustCore.core.num.U128.checked_shl (u .U128 a0) (u .U32 a1)))
  | "i128.checked_shl" =>
    some (optI (RustCore.core.num.I128.checked_shl (i .I128 a0) (u .U32 a1)))
  | "u64.checked_pow" => some (optU (RustCore.core.num.U64.checked_pow (u .U64 a0) (u .U32 a1)))
  | "u128.pow" => some (okU (RustCore.core.num.U128.pow (u .U128 a0) (u .U32 a1)))
  | "i128.from.u64" => some (okI (RustCore.I128.Insts.CoreConvertFromU64.from (u .U64 a0)))
  | "i64.from.u16" => some (okI (RustCore.I64.Insts.CoreConvertFromU16.from (u .U16 a0)))
  | "i16.try_from.i128" =>
    some (convI (RustCore.I16.Insts.CoreConvertTryFromI128TryFromIntError.try_from (i .I128 a0)))
  | "i64.try_from.i128" =>
    some (convI (RustCore.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from (i .I128 a0)))
  | "i64.try_from.u128" =>
    some (convI (RustCore.I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from (u .U128 a0)))
  | "i64.try_from.u64" =>
    some (convI (RustCore.I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from (u .U64 a0)))
  | "u128.try_from.i128" =>
    some (convU (RustCore.U128.Insts.CoreConvertTryFromI128TryFromIntError.try_from (i .I128 a0)))
  | "u16.try_from.u128" =>
    some (convU (RustCore.U16.Insts.CoreConvertTryFromU128TryFromIntError.try_from (u .U128 a0)))
  | "u16.try_from.u64" =>
    some (convU (RustCore.U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from (u .U64 a0)))
  | "u32.try_from.i64" =>
    some (convU (RustCore.U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from (i .I64 a0)))
  | "u64.try_from.i128" =>
    some (convU (RustCore.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from (i .I128 a0)))
  | "u64.try_from.u128" =>
    some (convU (RustCore.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from (u .U128 a0)))
  | _ => none

end RustCoreCompare

open RustCoreCompare in
/-- Compares every line of the vector file given as argument. -/
def main (args : List String) : IO UInt32 := do
  let path := args.headD "tests/rustcore/vectors.tsv"
  let text ← IO.FS.readFile path
  let mut n := 0
  let mut bad := 0
  let mut fns : List String := []
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let parts := (line.splitOn "\t").toArray
    let f := parts[0]!
    let expected := parts[parts.size - 1]!
    let inputs := parts.extract 1 (parts.size - 1)
    n := n + 1
    unless fns.contains f do fns := f :: fns
    match model f inputs with
    | some got =>
      if got != expected then
        bad := bad + 1
        IO.println s!"DIFF {line}\tmodel: {got}"
    | none =>
      bad := bad + 1
      IO.println s!"NO MODEL {line}"
  IO.println s!"rustcore vectors: {n} lines, {fns.length} functions, {bad} differing"
  return (if bad == 0 && n > 0 then 0 else 1)
