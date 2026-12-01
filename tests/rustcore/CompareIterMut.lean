/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Shared.RustCore.IterMut

/-!
# Comparison of the shared models of iteration over mutable borrows

Reads the vectors written by `tests/rustcore/gen_itermut.rs` (one call per line, with the result
the Rust standard library returned, printed as Rust's `{:?}` prints it) and evaluates the models
of `Shared/RustCore/IterMut.lean` on the same inputs: the adapter of `iter_mut().enumerate()`
driven by `Enumerate::next`, each yielded element written through the backward functions, and
`IterMut::all` after `next` calls. The record of the iterator is built as the translator builds
it for `IterMut<u64>` (its `next` from the translator library). Prints every line where the two
results differ, then one summary line; exits with code 1 when a line differs or names a function
without a model here, or when the file has no line.

Run from the repository root:
`lake env lean --run tests/rustcore/CompareIterMut.lean tests/rustcore/vectors_itermut.tsv`.
-/

open Aeneas Aeneas.Std

namespace RustCoreCompareIterMut

/-- The `u64` with the given value (modulo `2 ^ 64`). -/
def w (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

/-- The text of a call's result: `ok` and the value, `panic` for a failure. -/
def showRes {α : Type} (f : α → String) (r : Result α) : String :=
  match r.match with
  | .ok a => "ok " ++ f a
  | .vis _ _ => "panic"
  | .div => "div"

/-- `{:?}` of a `bool`. -/
def dB (b : Bool) : String := if b then "true" else "false"

/-- `{:?}` of a slice of numbers. -/
def dNats (l : List Nat) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

/-- `{:?}` of a slice of `u64`. -/
def dList (l : List U64) : String := dNats (l.map (·.val))

/-- A number. -/
def pN (s : String) : U64 := w s.toNat!

/-- `-` (no element) or numbers separated by commas. -/
def pList (s : String) : List U64 := if s == "-" then [] else (s.splitOn ",").map pN

/-- The slice with the given elements. -/
def sl (l : List U64) : Slice U64 :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (Nat.zero_le _)

/-- `step`: `x.wrapping_add(7 * i + 1)`. -/
def step (i : Nat) (x : U64) : U64 := w (x.val + 7 * i + 1)

/-- The predicate of `all_even`: `x % 2 == 0`. -/
def even (x : U64) : Result Bool := .ok (x.val % 2 == 0)

/-- The methods of the record whose `enumerate` is the provided method. -/
def base : RustCore.IteratorMut (core.slice.iter.IterMut U64) U64 where
  next := core.slice.iter.IteratorIterMut.next
  enumerate := fun self => .ok ({ iter := self, count := 0#usize }, fun e => e.iter)
  all := fun {F : Type} (inst : core.ops.function.FnMut F U64 Bool) =>
    RustCore.core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all inst

/-- The record of the `Iterator` trait for `IterMut<u64>` as the translator builds it: `next`
    from the translator library, `enumerate` the provided method, `all` the model. -/
def inst : RustCore.IteratorMut (core.slice.iter.IterMut U64) U64 :=
  { base with enumerate := RustCore.IteratorMut.enumerate.trait_default base }

/-- The adapter over `IterMut<u64>`. -/
abbrev Enum := core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut U64)

/-- `k` calls of `next` on the adapter; each `Some((i, x))` is given back as `step(i, x)`, a
    `None` as nothing. Returns the adapter, the composed backward function, and the indices
    yielded (`u64::MAX` for a `None`). -/
def nextK :
    Nat → Enum → (Enum → Enum) → List Nat → Result (Enum × (Enum → Enum) × List Nat)
  | 0, e, back, idx => .ok (e, back, idx)
  | k + 1, e, back, idx => do
    let (o, e1, nb) ← RustCore.IteratorEnumerateMut.next inst e
    match o with
    | none => nextK k e1 (fun e' => back (nb e' none)) (idx ++ [2 ^ 64 - 1])
    | some (i, x) =>
      nextK k e1 (fun e' => back (nb e' (some (i, step i.val x)))) (idx ++ [i.val])

/-- `enumerate_next`: the slice after the writes, and the indices yielded. -/
def enumerateNext (l : List U64) (k : Nat) : Result String := do
  let (im, imb) ← core.slice.Slice.iter_mut (sl l)
  let (e, tdb) ← inst.enumerate im
  let (e1, back, idx) ← nextK k e (fun e => e) []
  let s := imb (tdb (back e1))
  .ok s!"({dList s.val}, {dNats idx})"

/-- `k` calls of `next` on the iterator, each item given back unchanged. -/
def skipK : Nat → core.slice.iter.IterMut U64 →
    (core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64) →
    Result (core.slice.iter.IterMut U64 ×
      (core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64))
  | 0, it, back => .ok (it, back)
  | k + 1, it, back => do
    let (_, it1, nb) ← inst.next it
    skipK k it1 (fun it' => back (nb it' none))

/-- `all_even`: the answer, the number of elements left, and the slice afterwards. -/
def allEven (l : List U64) (k : Nat) : Result String := do
  let (im, imb) ← core.slice.Slice.iter_mut (sl l)
  let (it, back) ← skipK k im (fun it => it)
  let (b, it1, ab) ← inst.all (BuiltinFnMut U64 Bool) it even
  let s := imb (back (ab it1))
  .ok s!"({dB b}, {l.length - it1.i}, {dList s.val})"

/-- The model of a line: the function name and its inputs. -/
def model (f : String) (inputs : Array String) : Option String :=
  match f with
  | "enumerate_next" => some (showRes id (enumerateNext (pList inputs[0]!) inputs[1]!.toNat!))
  | "all_even" => some (showRes id (allEven (pList inputs[0]!) inputs[1]!.toNat!))
  | _ => none

end RustCoreCompareIterMut

open RustCoreCompareIterMut in
/-- Compares every line of the vector file with the model. -/
def main (args : List String) : IO UInt32 := do
  let path := args.headD "tests/rustcore/vectors_itermut.tsv"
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
  IO.println (s!"rustcore vectors (iteration over mutable borrows): {n} lines, " ++
    s!"{fns.length} functions, {bad} differing")
  return (if bad == 0 && n > 0 then 0 else 1)
