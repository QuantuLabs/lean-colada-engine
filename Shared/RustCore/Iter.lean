/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Shared.RustCore.Basic

/-!
# Shared models of iterators and ranges of Rust `core::iter`, `core::slice`, `core::array` and
`core::ops::range`

The iterator methods call the closure they receive through its `FnMut` instance; a closure may
keep a state, so the models thread it. The characterisations state each step of an iteration
(one equation per answer of `next` and of the closure) and, for a closure that keeps no state,
the result in terms of `List.all` and `List.any` on the elements not yet yielded.
-/

@[expose] public section

namespace RustCore

open Aeneas Aeneas.Std Result

universe u

/-- `Iterator::all` (provided method): "Tests if every element of the iterator matches a
    predicate. ... `all()` is short-circuiting; in other words, it will stop processing as soon
    as it finds a `false`, given that no matter what else happens, the result will also be
    `false`. An empty iterator returns `true`." -/
def core.iter.traits.iterator.Iterator.all.default {Self : Type _} {F : Type _}
    {Clause0_Item : Type _} (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F Clause0_Item Bool)
    (self : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (st : Self × F) => do
    let (o, it) ← IteratorInst.next st.1
    match o with
    | none => ok (.done (true, it))
    | some x => do
      let (b, f1) ← opsfunctionFnMutFTupleClause0_ItemBoolInst.call_mut st.2 x
      if b then ok (.cont (it, f1)) else ok (.done (false, it))) (self, f)

/-- `Iterator::any` (provided method): "Tests if any element of the iterator matches a
    predicate. ... `any()` is short-circuiting; in other words, it will stop processing as soon
    as it finds a `true`, given that no matter what else happens, the result will also be `true`.
    An empty iterator returns `false`." -/
def core.iter.traits.iterator.Iterator.any.default {Self : Type _} {F : Type _}
    {Clause0_Item : Type _} (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F Clause0_Item Bool)
    (self : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (st : Self × F) => do
    let (o, it) ← IteratorInst.next st.1
    match o with
    | none => ok (.done (false, it))
    | some x => do
      let (b, f1) ← opsfunctionFnMutFTupleClause0_ItemBoolInst.call_mut st.2 x
      if b then ok (.done (true, it)) else ok (.cont (it, f1))) (self, f)

/-- Calls the closure on the elements in order until it answers `stop`. Returns whether it did,
    and the position just after the last element read (counted from `i`). -/
def scanUntil {T : Type _} {F : Type _} (inst : core.ops.function.FnMut F T Bool) (stop : Bool)
    (f : F) : List T → Nat → Result (Bool × Nat)
  | [], i => ok (false, i)
  | x :: xs, i => do
    let (b, f1) ← inst.call_mut f x
    if b == stop then ok (true, i + 1) else scanUntil inst stop f1 xs (i + 1)

/-- `Iterator::all` on a slice iterator (same documentation as `Iterator::all`): reads the
    elements not yet yielded and stops after the first one that fails the predicate. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {T : Type _}
    {F : Type _} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T) (f : F) :
    Result (Bool × (core.slice.iter.Iter T)) := do
  let (failed, i) ← scanUntil inst false f (it.slice.val.drop it.i) it.i
  ok (!failed, { it with i := i })

/-- `Iterator::any` on a slice iterator (same documentation as `Iterator::any`): reads the
    elements not yet yielded and stops after the first one that satisfies the predicate. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any {T : Type _}
    {F : Type _} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T) (f : F) :
    Result (Bool × (core.slice.iter.Iter T)) := do
  let (found, i) ← scanUntil inst true f (it.slice.val.drop it.i) it.i
  ok (found, { it with i := i })

/-- Reads at most `k` elements with `next`. -/
def items {S I : Type} (next : S → Result ((Option I) × S)) : Nat → S → Result (List I)
  | 0, _ => ok []
  | k + 1, s => do
    let (o, s1) ← next s
    match o with
    | none => ok []
    | some x => do
      let xs ← items next k s1
      ok (x :: xs)

/-- Calls the closure on the elements in order, the first one numbered `i` and the numbers
    decreasing, until it answers `true`; returns that number. -/
def search {P I : Type} (f : core.ops.function.FnMut P I Bool) :
    P → List I → Nat → Result (Option Nat)
  | _, [], _ => ok none
  | p, x :: xs, i => do
    let (b, p1) ← f.call_mut p x
    if b then ok (some i) else search f p1 xs (i - 1)

/-- Calls `next_back` `k` times. -/
def back {S I : Type} (nextBack : S → Result ((Option I) × S)) : Nat → S → Result S
  | 0, s => ok s
  | k + 1, s => do
    let (_, s1) ← nextBack s
    back nextBack k s1

/-- `Iterator::rposition` on a slice iterator: "Searches for an element in an iterator from the
    right, returning its index. `rposition()` takes a closure that returns `true` or `false`. It
    applies this closure to each element of the iterator, starting from the end, and if one of
    them returns `true`, then `rposition()` returns `Some(index)`. If all of them return `false`,
    it returns `None`. `rposition()` is short-circuiting; in other words, it will stop processing
    as soon as it finds a `true`." -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition {T : Type _}
    {P : Type _} {Clause1_Clause0_Item : Type _} {Clause2_Clause0_Item : Type _}
    (fnInst : core.ops.function.FnMut P Clause1_Clause0_Item Bool)
    (esInst : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T)
      Clause1_Clause0_Item)
    (deInst : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T)
      Clause2_Clause0_Item)
    (it : core.slice.iter.Iter T) (p : P) :
    Result ((Option Std.Usize) × (core.slice.iter.Iter T)) := do
  let xs ← items esInst.iteratorInst.next (it.slice.len.val - it.i) it
  let o ← search fnInst p xs.reverse (xs.length - 1)
  match o with
  | some i => do
    let it1 ← back deInst.next_back (xs.length - i) it
    ok (some ⟨BitVec.ofNat _ i⟩, it1)
  | none => do
    let it1 ← back deInst.next_back xs.length it
    ok (none, it1)

/-- `core::array::iter::IntoIter<T, N>`: "A by-value array iterator." The elements not yet
    yielded, in order. -/
structure core.array.iter.IntoIter (T : Type u) (N : Std.Usize) where
  rest : List T

/-- `impl IntoIterator for [T; N]`, `into_iter`: "Creates a consuming iterator, that is, one that
    moves each value out of the array (from start to end)." -/
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type _} {N : Std.Usize}
    (a : Array T N) : Result (core.array.iter.IntoIter T N) :=
  ok ⟨a.val⟩

/-- `impl Iterator for array::IntoIter<T, N>`, `next`: yields the next element, `None` once all
    have been yielded. -/
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _} {N : Std.Usize}
    (it : core.array.iter.IntoIter T N) : Result ((Option T) × (core.array.iter.IntoIter T N)) :=
  match it.rest with
  | [] => ok (none, it)
  | x :: xs => ok (some x, ⟨xs⟩)

/-- `RangeInclusive::contains`: "Returns `true` if `item` is contained in the range." Once the
    range has been exhausted by iteration its end bound is excluded, as in the standard library
    (`end_bound` is `Excluded(&self.end)` when `self.exhausted`). -/
def core.ops.range.RangeInclusive.contains {Idx : Type _} {U : Type _}
    (_cmpPartialOrdInst : core.cmp.PartialOrd Idx Idx)
    (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U)
    (cmpPartialOrdInst2 : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx)
    (item : U) : Result Bool := do
  let lo ← cmpPartialOrdInst1.le r.start item
  if lo then (if r.exhausted then cmpPartialOrdInst2.lt item r.«end»
    else cmpPartialOrdInst2.le item r.«end») else ok false

/-! ## Characterisation -/

theorem loop_cont {α β : Type _} (body : α → Result (ControlFlow α β)) (x y : α)
    (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop, h, bind_ok]

theorem loop_done {α β : Type _} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop, h, bind_ok]

section
variable {Self F Item : Type _}
  (I : core.iter.traits.iterator.Iterator Self Item) (inst : core.ops.function.FnMut F Item Bool)

theorem core.iter.traits.iterator.Iterator.all.default_none (self it : Self) (f : F)
    (h : I.next self = ok (none, it)) :
    core.iter.traits.iterator.Iterator.all.default I inst self f = ok (true, it) := by
  unfold core.iter.traits.iterator.Iterator.all.default
  apply loop_done
  simp [h]

theorem core.iter.traits.iterator.Iterator.all.default_some_true (self it : Self) (f f1 : F)
    (x : Item) (h : I.next self = ok (some x, it)) (hf : inst.call_mut f x = ok (true, f1)) :
    core.iter.traits.iterator.Iterator.all.default I inst self f =
      core.iter.traits.iterator.Iterator.all.default I inst it f1 := by
  unfold core.iter.traits.iterator.Iterator.all.default
  apply loop_cont
  simp [h, hf]

theorem core.iter.traits.iterator.Iterator.all.default_some_false (self it : Self) (f f1 : F)
    (x : Item) (h : I.next self = ok (some x, it)) (hf : inst.call_mut f x = ok (false, f1)) :
    core.iter.traits.iterator.Iterator.all.default I inst self f = ok (false, it) := by
  unfold core.iter.traits.iterator.Iterator.all.default
  apply loop_done
  simp [h, hf]

theorem core.iter.traits.iterator.Iterator.any.default_none (self it : Self) (f : F)
    (h : I.next self = ok (none, it)) :
    core.iter.traits.iterator.Iterator.any.default I inst self f = ok (false, it) := by
  unfold core.iter.traits.iterator.Iterator.any.default
  apply loop_done
  simp [h]

theorem core.iter.traits.iterator.Iterator.any.default_some_true (self it : Self) (f f1 : F)
    (x : Item) (h : I.next self = ok (some x, it)) (hf : inst.call_mut f x = ok (true, f1)) :
    core.iter.traits.iterator.Iterator.any.default I inst self f = ok (true, it) := by
  unfold core.iter.traits.iterator.Iterator.any.default
  apply loop_done
  simp [h, hf]

theorem core.iter.traits.iterator.Iterator.any.default_some_false (self it : Self) (f f1 : F)
    (x : Item) (h : I.next self = ok (some x, it)) (hf : inst.call_mut f x = ok (false, f1)) :
    core.iter.traits.iterator.Iterator.any.default I inst self f =
      core.iter.traits.iterator.Iterator.any.default I inst it f1 := by
  unfold core.iter.traits.iterator.Iterator.any.default
  apply loop_cont
  simp [h, hf]

end

/-- With a closure that keeps no state, `scanUntil` answers whether some element has the
    predicate value `stop`. -/
theorem scanUntil_val {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (p : T → Bool)
    (f : F) (hp : ∀ x, inst.call_mut f x = ok (p x, f)) (stop : Bool) :
    ∀ (xs : List T) (i : Nat),
      ∃ j, scanUntil inst stop f xs i = ok (xs.any (fun x => p x == stop), j)
  | [], i => ⟨i, rfl⟩
  | x :: xs, i => by
    obtain ⟨j, hj⟩ := scanUntil_val inst p f hp stop xs (i + 1)
    by_cases hx : p x = stop
    · refine ⟨i + 1, ?_⟩
      subst hx
      simp [scanUntil, hp]
    · refine ⟨j, ?_⟩
      have hx' : (p x == stop) = false := by simpa using hx
      simp [scanUntil, hp, hx', hj, hx]

theorem any_beq_false {T : Type _} (p : T → Bool) :
    ∀ xs : List T, (xs.any fun x => p x == false) = !(xs.all p)
  | [] => rfl
  | x :: xs => by
    have ih := any_beq_false p xs
    cases h : p x <;> simp_all

/-- With a closure that keeps no state, `all` on a slice iterator is `List.all` on the elements
    not yet yielded. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all_val {T F : Type _}
    (inst : core.ops.function.FnMut F T Bool) (p : T → Bool) (f : F)
    (hp : ∀ x, inst.call_mut f x = ok (p x, f)) (it : core.slice.iter.Iter T) :
    ∃ j, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all inst it f =
      ok ((it.slice.val.drop it.i).all p, { it with i := j }) := by
  obtain ⟨j, hj⟩ := scanUntil_val inst p f hp false (it.slice.val.drop it.i) it.i
  refine ⟨j, ?_⟩
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  rw [hj, any_beq_false]
  simp

/-- With a closure that keeps no state, `any` on a slice iterator is `List.any` on the elements
    not yet yielded. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any_val {T F : Type _}
    (inst : core.ops.function.FnMut F T Bool) (p : T → Bool) (f : F)
    (hp : ∀ x, inst.call_mut f x = ok (p x, f)) (it : core.slice.iter.Iter T) :
    ∃ j, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst it f =
      ok ((it.slice.val.drop it.i).any p, { it with i := j }) := by
  obtain ⟨j, hj⟩ := scanUntil_val inst p f hp true (it.slice.val.drop it.i) it.i
  refine ⟨j, ?_⟩
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  rw [hj]
  simp

theorem Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter_eq {T : Type _}
    {N : Std.Usize} (a : Array T N) :
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter a = ok ⟨a.val⟩ := rfl

theorem core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next_nil {T : Type _}
    {N : Std.Usize} :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      (⟨[]⟩ : core.array.iter.IntoIter T N) = ok (none, ⟨[]⟩) := rfl

theorem core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next_cons {T : Type _}
    {N : Std.Usize} (x : T) (xs : List T) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      (⟨x :: xs⟩ : core.array.iter.IntoIter T N) = ok (some x, ⟨xs⟩) := rfl

/-- With comparisons that answer, `contains` is `start ≤ item` and `item ≤ end` (`item < end`
    once the range is exhausted). -/
theorem core.ops.range.RangeInclusive.contains_val {Idx U : Type _}
    (i0 : core.cmp.PartialOrd Idx Idx) (i1 : core.cmp.PartialOrd Idx U)
    (i2 : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (item : U)
    (lo lt le : Bool) (h1 : i1.le r.start item = ok lo) (h2 : i2.lt item r.«end» = ok lt)
    (h3 : i2.le item r.«end» = ok le) :
    core.ops.range.RangeInclusive.contains i0 i1 i2 r item =
      ok (lo && if r.exhausted then lt else le) := by
  unfold core.ops.range.RangeInclusive.contains
  cases lo <;> cases r.exhausted <;> simp [h1, h2, h3]

theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition_eq
    {T P I1 I2 : Type _} (fnInst : core.ops.function.FnMut P I1 Bool)
    (esInst : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T) I1)
    (deInst : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T) I2)
    (it : core.slice.iter.Iter T) (p : P) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition fnInst esInst
      deInst it p = (do
        let xs ← items esInst.iteratorInst.next (it.slice.len.val - it.i) it
        let o ← search fnInst p xs.reverse (xs.length - 1)
        match o with
        | some i => do
          let it1 ← back deInst.next_back (xs.length - i) it
          ok (some ⟨BitVec.ofNat _ i⟩, it1)
        | none => do
          let it1 ← back deInst.next_back xs.length it
          ok (none, it1)) := rfl


/-- With a closure that keeps no state, `search` answers `i - k` for the first element, at
    position `k`, for which the closure answers `true`, and `None` when there is none. -/
theorem search_val {P I : Type} (f : core.ops.function.FnMut P I Bool) (pr : I → Bool) (q : P)
    (hp : ∀ x, f.call_mut q x = ok (pr x, q)) :
    ∀ (xs : List I) (i : Nat), search f q xs i = ok ((xs.findIdx? pr).map (fun k => i - k))
  | [], _ => rfl
  | x :: xs, i => by
    have ih := search_val f pr q hp xs (i - 1)
    cases h : pr x
    · have e : search f q (x :: xs) i = search f q xs (i - 1) := by
        simp only [search, hp, bind_ok, h]
        rfl
      rw [e, ih, List.findIdx?_cons, h]
      cases xs.findIdx? pr with
      | none => rfl
      | some k =>
        have hk : i - 1 - k = i - (k + 1) := by omega
        simp only [Bool.false_eq_true, ite_false, Option.map_some, hk]
    · simp [search, hp, h, List.findIdx?_cons]

/-- With a closure that keeps no state and an iterator whose remaining elements are `xs`,
    `rposition` answers the index, counted from the first remaining element, of the last element
    for which the closure answers `true` (`None` when there is none), and moves the iterator back
    past the elements it examined. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition_val
    {T P I1 I2 : Type} (fnInst : core.ops.function.FnMut P I1 Bool)
    (esInst : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T) I1)
    (deInst : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T) I2)
    (it : core.slice.iter.Iter T) (p : P) (pr : I1 → Bool) (xs : List I1)
    (hp : ∀ x, fnInst.call_mut p x = ok (pr x, p))
    (hxs : items esInst.iteratorInst.next (it.slice.len.val - it.i) it = ok xs) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition fnInst esInst
      deInst it p =
      (match (xs.reverse.findIdx? pr).map (fun k => xs.length - 1 - k) with
        | some i => do
          let it1 ← back deInst.next_back (xs.length - i) it
          ok (some ⟨BitVec.ofNat _ i⟩, it1)
        | none => do
          let it1 ← back deInst.next_back xs.length it
          ok (none, it1)) := by
  simp only [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition, hxs,
    bind_ok, search_val fnInst pr p hp]

end RustCore
