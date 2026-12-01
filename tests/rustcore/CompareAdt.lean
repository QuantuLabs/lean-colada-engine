/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Shared.RustCore.Convert
import Shared.RustCore.Option
import Shared.RustCore.Result
import Shared.RustCore.Cmp
import Shared.RustCore.Iter

/-!
# Comparison of the shared models of Rust `core` that take closures or instances

Reads the vectors written by `tests/rustcore/gen_adt.rs` (one call per line, with the result the
Rust standard library returned, printed as Rust's `{:?}` prints it) and evaluates the shared
model of `Shared/RustCore` on the same inputs, with the same closures and `u64` elements. Prints
every line where the two results differ, then one summary line; exits with code 1 when a line
differs or names a function without a model here, or when the file has no line.

Run from the repository root:
`lake env lean --run tests/rustcore/CompareAdt.lean tests/rustcore/vectors_adt.tsv`.
-/

open Aeneas Aeneas.Std

namespace RustCoreCompareAdt

/-- The `u64` with the given value. -/
def w (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

/-- The text of a call's result: `ok` and the value, `panic` for a failure. -/
def showRes {α : Type} (f : α → String) (r : Result α) : String :=
  match r.match with
  | .ok a => "ok " ++ f a
  | .vis _ _ => "panic"
  | .div => "div"

/-! ## Rust's `{:?}` text of the values -/

/-- `{:?}` of a `u64`. -/
def dU (v : U64) : String := toString v.val

/-- `{:?}` of an `Option<u64>`. -/
def dOpt (o : Option U64) : String :=
  match o with
  | some v => s!"Some({v.val})"
  | none => "None"

/-- `{:?}` of a `Result<u64, u64>`. -/
def dRes (r : core.result.Result U64 U64) : String :=
  match r with
  | .Ok v => s!"Ok({v.val})"
  | .Err e => s!"Err({e.val})"

/-- `{:?}` of a `bool`. -/
def dB (b : Bool) : String := if b then "true" else "false"

/-- `{:?}` of an `Ordering`. -/
def dOrd (o : Ordering) : String :=
  match o with
  | .lt => "Less"
  | .eq => "Equal"
  | .gt => "Greater"

/-- `{:?}` of a slice of `u64`. -/
def dList (l : List U64) : String := "[" ++ ", ".intercalate (l.map dU) ++ "]"

/-! ## The inputs as the generator writes them -/

/-- A number. -/
def pN (s : String) : U64 := w s.toNat!

/-- `none` or a number. -/
def pOpt (s : String) : Option U64 := if s == "none" then none else some (pN s)

/-- `ok:n` or `err:n`. -/
def pRes (s : String) : core.result.Result U64 U64 :=
  match s.splitOn ":" with
  | ["ok", n] => .Ok (pN n)
  | [_, n] => .Err (pN n)
  | _ => .Err (w 0)

/-- `-` (no element) or numbers separated by commas. -/
def pList (s : String) : List U64 := if s == "-" then [] else (s.splitOn ",").map pN

/-- `true` or `false`. -/
def pB (s : String) : Bool := s == "true"

/-- `Less`, `Equal` or `Greater`. -/
def pOrd (s : String) : Ordering :=
  match s with
  | "Less" => .lt
  | "Equal" => .eq
  | _ => .gt

/-- A pair. -/
def pPair (s : String) : U64 × U64 :=
  match pList s with
  | [a, b] => (a, b)
  | _ => (w 0, w 0)

/-- A triple. -/
def pTriple (s : String) : U64 × U64 × U64 :=
  match pList s with
  | [a, b, c] => (a, b, c)
  | _ => (w 0, w 0, w 0)

/-- A quadruple. -/
def pQuad (s : String) : U64 × U64 × U64 × U64 :=
  match pList s with
  | [a, b, c, d] => (a, b, c, d)
  | _ => (w 0, w 0, w 0, w 0)

/-- The slice with the given elements. -/
def sl (l : List U64) : Slice U64 :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (Nat.zero_le _)

/-- The array of three elements with the given elements. -/
def ar3 (l : List U64) : Aeneas.Std.Array U64 3#usize :=
  if h : l.length = (3#usize).val then Aeneas.Std.Array.from l h
  else Aeneas.Std.Array.from [w 0, w 0, w 0] (by decide)

/-! ## The closures of the generator and the instances for `u64` -/

/-- `half_unless3`: `None` for a multiple of 3, else `Some(x / 2)`. -/
def halfUnless3 (x : U64) : Result (Option U64) :=
  .ok (if x.val % 3 = 0 then none else some (w (x.val / 2)))

/-- `even`: `x % 2 == 0`. -/
def even (x : U64) : Result Bool := .ok (x.val % 2 == 0)

/-- `third`: `x / 3`. -/
def third (x : U64) : Result U64 := .ok (w (x.val / 3))

/-- `res_half`: `Err(x)` for a multiple of 3, else `Ok(x / 2)`. -/
def resHalf (x : U64) : Result (core.result.Result U64 U64) :=
  .ok (if x.val % 3 = 0 then .Err x else .Ok (w (x.val / 2)))

/-- `PartialEq` of `u64`. -/
def peq : core.cmp.PartialEq U64 U64 := { eq := fun a b => .ok (a.val == b.val) }

/-- `PartialOrd` of `u64`. -/
def pord : core.cmp.PartialOrd U64 U64 :=
  { partialEqInst := peq, partial_cmp := fun a b => .ok (some (compare a.val b.val)) }

/-- `Ord` of `u64`. -/
def ordU : core.cmp.Ord U64 :=
  { eqInst := { partialEqInst := peq }, partialOrdInst := pord
    cmp := fun a b => .ok (compare a.val b.val) }

/-- `Clone` of `u64`. -/
def cloneU : core.clone.Clone U64 := { clone := fun x => .ok x }

/-- `Default` of `u64`. -/
def defaultU : core.default.Default U64 := ⟨.ok (w 0)⟩

/-- The iterator of a slice, at its first element. -/
def it (l : List U64) : core.slice.iter.Iter U64 := { slice := sl l, i := 0 }

/-- `ExactSizeIterator` of the slice iterator. -/
def esInst : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter U64) U64 :=
  { iteratorInst := core.iter.traits.iterator.IteratorSliceIter U64 }

/-- `DoubleEndedIterator` of the slice iterator. -/
def deInst : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter U64) U64 :=
  { iteratorInst := core.iter.traits.iterator.IteratorSliceIter U64
    next_back := core.slice.iter.IteratorSliceIter.next_back }

/-- `Iterator` of the by-value iterator of an array of three elements. -/
def intoIterInst :
    core.iter.traits.iterator.Iterator (RustCore.core.array.iter.IntoIter U64 3#usize) U64 :=
  { next := RustCore.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next }

/-! ## The calls -/

/-- `Option<&mut u64>::ok_or(9)` on the borrowed option, then `7` written through the borrow:
    the forward result and the option given back. -/
def okOrWrite (o : Option U64) : Result String := do
  let (x, backAs) ← RustCore.core.option.Option.as_mut o
  let (r, backOk) ← RustCore.okOrBack x (w 9)
  let r' : core.result.Result U64 U64 :=
    match r with
    | .Ok _ => .Ok (w 7)
    | .Err e => .Err e
  .ok s!"({dRes r}, {dOpt (backAs (backOk r'))})"

/-- `?` on a `Result<&mut u64, u64>`, then `7` written through the borrow: the result of the
    function and the value given back (`-` when there is no borrowed value). -/
def branchWrite (r : core.result.Result U64 U64) : Result String := do
  let (cf, back) ← RustCore.branchBack r
  match cf with
  | .Continue _ =>
    let v :=
      match back (.Continue (w 7)) with
      | .Ok v => toString v.val
      | .Err _ => "-"
    .ok s!"(Ok(()), {v})"
  | .Break (.Err e) => .ok s!"(Err({e.val}), -)"
  | .Break (.Ok n) => nomatch n

/-- `?` on an `Option<u64>` in a function that returns `Some(v / 2)`. Of the 218
`option.question` lines, the one `none` line reaches `from_residual`. -/
def question (o : Option U64) : Result (Option U64) := do
  let cf ← RustCore.core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | .Continue v => .ok (some (w (v.val / 2)))
  | .Break r =>
    RustCore.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual U64 r

/-- The text of the first component of a slice iterator's answer. -/
def onFst {β : Type} (g : β → String) (p : β × core.slice.iter.Iter U64) : String :=
  g p.1

/-- The shared model's result on the inputs of a line, or `none` for an unknown function. -/
def model (f : String) (a : Array String) : Option String :=
  let a0 := a.getD 0 ""
  let a1 := a.getD 1 ""
  let a2 := a.getD 2 ""
  let a3 := a.getD 3 ""
  match f with
  | "option.and_then" => some (showRes dOpt (RustCore.core.option.Option.and_then
      (BuiltinFnOnce U64 (Option U64)) (pOpt a0) halfUnless3))
  | "option.filter" => some (showRes dOpt (RustCore.core.option.Option.filter
      (BuiltinFnOnce U64 Bool) (pOpt a0) even))
  | "option.is_none_or" => some (showRes dB (RustCore.core.option.Option.is_none_or
      (BuiltinFnOnce U64 Bool) (pOpt a0) even))
  | "option.ok_or_else" => some (showRes dRes (RustCore.core.option.Option.ok_or_else
      (BuiltinFnOnce Unit U64) (pOpt a0) (fun _ => .ok (w 9))))
  | "option.or_else" => some (showRes dOpt (RustCore.core.option.Option.or_else
      (BuiltinFnOnce Unit (Option U64)) (pOpt a0) (fun _ => .ok (some (w 42)))))
  | "option.copied" =>
    some (showRes dOpt (RustCore.core.option.OptionShared0T.copied ⟨cloneU⟩ (pOpt a0)))
  | "option.clone" =>
    some (showRes dOpt (RustCore.core.option.Option.Insts.CoreCloneClone.clone cloneU (pOpt a0)))
  | "option.as_mut.write7" => some (showRes dOpt (do
      let (o, back) ← RustCore.core.option.Option.as_mut (pOpt a0)
      .ok (back (o.map (fun _ => w 7)))))
  | "option.question" => some (showRes dOpt (question (pOpt a0)))
  | "option.as_mut.ok_or.write7" => some (showRes id (okOrWrite (pOpt a0)))
  | "option.map_or" => some (showRes dU (RustCore.core.option.Option.map_or
      (BuiltinFnOnce U64 U64) (pOpt a0) (pN a1) third))
  | "option.eq" => some (showRes dB
      (RustCore.core.option.Option.Insts.CoreCmpPartialEqOption.eq peq (pOpt a0) (pOpt a1)))
  | "option.transpose" =>
    let o := if a0 == "none" then none else some (pRes a0)
    some (showRes (fun r => match r with
        | .Ok x => s!"Ok({dOpt x})"
        | .Err e => s!"Err({e.val})")
      (RustCore.core.option.OptionResult.transpose o))
  | "bool.then_some" => some (showRes dOpt (RustCore.core.bool.Bool.then_some (pB a0) (pN a1)))
  | "result.and_then" => some (showRes dRes (RustCore.core.result.Result.and_then
      (BuiltinFnOnce U64 (core.result.Result U64 U64)) (pRes a0) resHalf))
  | "result.is_err" => some (showRes dB (RustCore.core.result.Result.is_err (pRes a0)))
  | "result.is_ok_and" => some (showRes dB (RustCore.core.result.Result.is_ok_and
      (BuiltinFnOnce U64 Bool) (pRes a0) even))
  | "result.ok" => some (showRes dOpt (RustCore.core.result.Result.ok (pRes a0)))
  | "result.unwrap_or_else" => some (showRes dU (RustCore.core.result.Result.unwrap_or_else
      (BuiltinFnOnce U64 U64) (pRes a0) (fun e => .ok (w (e.val / 2)))))
  | "result.map_or" => some (showRes dU (RustCore.core.result.Result.map_or
      (BuiltinFnOnce U64 U64) (pRes a0) (pN a1) third))
  | "result.or" => some (showRes dRes (RustCore.core.result.Result.or (pRes a0) (pRes a1)))
  | "result.as_mut.question.write7" => some (showRes id (branchWrite (pRes a0)))
  | "ordering.eq" => some (showRes dB
      (RustCore.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq (pOrd a0) (pOrd a1)))
  | "pair.eq" => some (showRes dB
      (RustCore.Pair.Insts.CoreCmpPartialEqPair.eq peq peq (pPair a0) (pPair a1)))
  | "pair.ne" => some (showRes dB
      (RustCore.Pair.Insts.CoreCmpPartialEqPair.ne peq peq (pPair a0) (pPair a1)))
  | "triple.ne" => some (showRes dB (RustCore.TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne
      peq peq peq (pTriple a0) (pTriple a1)))
  | "quad.cmp" => some (showRes dOrd (RustCore.TupleWVUT.Insts.CoreCmpOrd.cmp
      ordU ordU ordU ordU (pQuad a0) (pQuad a1)))
  | "array3.cmp" => some (showRes dOrd
      (RustCore.Array.Insts.CoreCmpOrd.cmp ordU (ar3 (pList a0)) (ar3 (pList a1))))
  | "slice.eq.array3" => some (showRes dB
      (RustCore.Slice.Insts.CoreCmpPartialEqArray.eq peq (sl (pList a0)) (ar3 (pList a1))))
  | "slice.ne.array3" => some (showRes dB
      (RustCore.Slice.Insts.CoreCmpPartialEqArray.ne peq (sl (pList a0)) (ar3 (pList a1))))
  | "ref_slice.eq.array3" => some (showRes dB
      (RustCore.Shared0Slice.Insts.CoreCmpPartialEqArray.eq peq (sl (pList a0)) (ar3 (pList a1))))
  | "pair.default" => some (showRes (fun p => s!"({p.1.val}, {p.2.val})")
      (RustCore.Pair.Insts.CoreDefaultDefault.default defaultU defaultU))
  | "range_inclusive.contains" => some (showRes dB
      (RustCore.core.ops.range.RangeInclusive.contains pord pord pord
        ⟨pN a0, pN a1, pB a2⟩ (pN a3)))
  | "slice_iter.all" => some (showRes (onFst dB)
      (RustCore.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
        (BuiltinFnMut U64 Bool) (it (pList a0)) even))
  | "slice_iter.any" => some (showRes (onFst dB)
      (RustCore.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        (BuiltinFnMut U64 Bool) (it (pList a0)) even))
  | "slice_iter.rposition" => some (showRes (onFst (fun (o : Option Usize) => match o with
        | some i => s!"Some({i.val})"
        | none => "None"))
      (RustCore.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
        (BuiltinFnMut U64 Bool) esInst deInst (it (pList a0)) even))
  | "array3.into_iter.all" => some (showRes (fun p => dB p.1) (do
      let i ← RustCore.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (ar3 (pList a0))
      RustCore.core.iter.traits.iterator.Iterator.all.default intoIterInst
        (BuiltinFnMut U64 Bool) i even))
  | "array3.into_iter.any" => some (showRes (fun p => dB p.1) (do
      let i ← RustCore.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (ar3 (pList a0))
      RustCore.core.iter.traits.iterator.Iterator.any.default intoIterInst
        (BuiltinFnMut U64 Bool) i even))
  | "array3.into_iter.next" => some (showRes (fun p => s!"({dOpt p.1}, {dList p.2.rest})") (do
      let i ← RustCore.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (ar3 (pList a0))
      RustCore.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next i))
  | "into.i128.call_once" => some (showRes (fun (v : I128) => toString v.val)
      (RustCore.P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once
        ⟨RustCore.I128.Insts.CoreConvertFromU64.from⟩ RustCore.I128.Insts.CoreConvertFromU64.from
        (pN a0)))
  | _ => none

end RustCoreCompareAdt

open RustCoreCompareAdt in
/-- Compares every line of the vector file given as argument. -/
def main (args : List String) : IO UInt32 := do
  let path := args.headD "tests/rustcore/vectors_adt.tsv"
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
  IO.println (s!"rustcore vectors (closures and instances): {n} lines, " ++
    s!"{fns.length} functions, {bad} differing")
  return (if bad == 0 && n > 0 then 0 else 1)
