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
keep a state, so the models thread it. The characterisations state each step of the generic `all`
and `any` (one equation per answer of `next` and of the closure). For the slice iterator's `all`,
`any` and `rposition` they state the whole result, the answer and the iterator returned, for
every closure: from the closure's answers along the elements it is called on (`_answers`), and
when one of its calls fails or does not terminate (`_fail`, `_div`); for a closure that keeps no
state the result follows in terms of `List.findIdx?` on the elements not yet yielded (`_pred`).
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
    predicate value `stop`. `scanUntil_pred` gives the position returned as well. -/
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
    not yet yielded. The iterator returned is stated by `all_pred`, and the result for every
    closure by `all_answers`, `all_fail` and `all_div`. -/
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
    not yet yielded. The iterator returned is stated by `any_pred`, and the result for every
    closure by `any_answers`, `any_fail` and `any_div`. -/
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

/-- The definition of `rposition` as an equation. Its result is stated by `rposition_answers`,
    `rposition_fail`, `rposition_div` and `rposition_pred`. -/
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
    past the elements it examined. The iterator returned is stated by `rposition_pred`, for the
    slice iterator's own `next` and `next_back`, and the result for every closure by
    `rposition_answers`, `rposition_fail` and `rposition_div`. -/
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

/-! ## Characterisation for every closure

The closure of `all`, `any` and `rposition` is called through its `FnMut` instance and may keep a
state. The statements below give its answers position by position along the elements it is called
on: `g j` is the state before the call at position `j` (`g 0` is the state passed in) and `p j` is
the answer, the call leaving the state `g (j + 1)`. Only the calls the model makes are
constrained: those up to the first answer that ends the scan. A call that fails or does not
terminate gives the model's result (`_fail`, `_div`). The statements for a closure that keeps no
state (`_pred`) are derived from them. -/

/-- The first position below `n + 1` at which `r` holds is `0` when `r 0` holds, and otherwise
    one more than the first position below `n` at which `r` holds one position further on. -/
theorem find?_range_succ (r : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).find? r =
      if r 0 then some 0 else ((List.range n).find? (fun k => r (k + 1))).map (· + 1) := by
  rw [List.range_succ_eq_map]
  cases h : r 0 <;> simp [List.find?_map, h]

/-- When `r` reads at each position below `xs.length` the predicate `q` of the element there, the
    first position at which `r` holds is the index that `List.findIdx? q` gives. -/
theorem find?_range_eq_findIdx? {α : Type _} (q : α → Bool) :
    ∀ (xs : List α) (r : Nat → Bool), (∀ k (h : k < xs.length), r k = q xs[k]) →
      (List.range xs.length).find? r = xs.findIdx? q
  | [], _, _ => rfl
  | x :: xs, r, h => by
    have h0 : r 0 = q x := h 0 (by simp)
    have ih := find?_range_eq_findIdx? q xs (fun k => r (k + 1))
      (fun k hk => by
        have h1 := h (k + 1) (by simp only [List.length_cons]; omega)
        rw [List.getElem_cons_succ] at h1
        exact h1)
    rw [List.length_cons, find?_range_succ, ih, h0, List.findIdx?_cons]

/-- `scanUntil` when the closure answers `p j` from the state `g j` at each position `j` it is
    called on: `true` and the position just after the first element whose answer is `stop`, or
    `false` and the position just after the last element when no answer is `stop` (positions
    counted from `i`). -/
theorem scanUntil_answers {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (stop : Bool) :
    ∀ (xs : List T) (p : Nat → Bool) (g : Nat → F),
      (∀ j (h : j < xs.length), (∀ k < j, p k ≠ stop) →
        inst.call_mut (g j) xs[j] = ok (p j, g (j + 1))) →
      ∀ i, scanUntil inst stop (g 0) xs i =
        match (List.range xs.length).find? (fun k => p k == stop) with
        | some k => ok (true, i + k + 1)
        | none => ok (false, i + xs.length)
  | [], _, _, _, i => by simp [scanUntil]
  | x :: xs, p, g, hg, i => by
    have h0 : inst.call_mut (g 0) x = ok (p 0, g 1) :=
      hg 0 (by simp) (fun k hk => absurd hk (Nat.not_lt_zero k))
    rw [List.length_cons, find?_range_succ]
    by_cases hs : p 0 = stop
    · simp [scanUntil, h0, hs]
    · have ih := scanUntil_answers inst stop xs (fun k => p (k + 1)) (fun k => g (k + 1))
        (fun j hj hpre => by
          have h1 := hg (j + 1) (by simp only [List.length_cons]; omega) (fun k hk => by
            cases k with
            | zero => exact hs
            | succ k => exact hpre k (by omega))
          rw [List.getElem_cons_succ] at h1
          exact h1)
        (i + 1)
      have hs' : (p 0 == stop) = false := by simpa using hs
      simp only [Nat.zero_add] at ih
      simp only [scanUntil, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, hs', Bool.false_eq_true,
        ite_false, ih]
      cases (List.range xs.length).find? (fun k => p (k + 1) == stop) with
      | none =>
        simp only [Option.map_none, ok.injEq, Prod.mk.injEq, true_and]
        omega
      | some k =>
        simp only [Option.map_some, ok.injEq, Prod.mk.injEq, true_and]
        omega

/-- `scanUntil` when the closure answers `p j ≠ stop` from the state `g j` at each position
    `j < k` and its call at position `k` fails with `e`: the same failure. -/
theorem scanUntil_fail {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (stop : Bool)
    (e : Error) :
    ∀ (xs : List T) (p : Nat → Bool) (g : Nat → F) (k : Nat) (hk : k < xs.length),
      (∀ j (h : j < k), p j ≠ stop ∧
        inst.call_mut (g j) (xs[j]'(Nat.lt_trans h hk)) = ok (p j, g (j + 1))) →
      inst.call_mut (g k) xs[k] = fail e →
      ∀ i, scanUntil inst stop (g 0) xs i = fail e
  | [], _, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, p, g, 0, _, _, he, i => by
    rw [List.getElem_cons_zero] at he
    simp only [scanUntil, he, bind_fail]
  | x :: xs, p, g, k + 1, hk, hpre, he, i => by
    obtain ⟨hs, h0⟩ := hpre 0 (Nat.succ_pos k)
    have ih := scanUntil_fail inst stop e xs (fun j => p (j + 1)) (fun j => g (j + 1)) k
      (by simp only [List.length_cons] at hk; omega)
      (fun j hj => by
        obtain ⟨a, b⟩ := hpre (j + 1) (by omega)
        rw [List.getElem_cons_succ] at b
        exact ⟨a, b⟩)
      (by rw [List.getElem_cons_succ] at he; exact he) (i + 1)
    have hs' : (p 0 == stop) = false := by simpa using hs
    rw [List.getElem_cons_zero] at h0
    simp only [Nat.zero_add] at ih h0
    simp only [scanUntil, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, hs', Bool.false_eq_true,
      ite_false, ih]

/-- `scanUntil` when the closure answers `p j ≠ stop` from the state `g j` at each position
    `j < k` and its call at position `k` does not terminate: it does not terminate. -/
theorem scanUntil_div {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (stop : Bool) :
    ∀ (xs : List T) (p : Nat → Bool) (g : Nat → F) (k : Nat) (hk : k < xs.length),
      (∀ j (h : j < k), p j ≠ stop ∧
        inst.call_mut (g j) (xs[j]'(Nat.lt_trans h hk)) = ok (p j, g (j + 1))) →
      inst.call_mut (g k) xs[k] = div →
      ∀ i, scanUntil inst stop (g 0) xs i = div
  | [], _, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, p, g, 0, _, _, he, i => by
    rw [List.getElem_cons_zero] at he
    simp only [scanUntil, he, bind_div]
  | x :: xs, p, g, k + 1, hk, hpre, he, i => by
    obtain ⟨hs, h0⟩ := hpre 0 (Nat.succ_pos k)
    have ih := scanUntil_div inst stop xs (fun j => p (j + 1)) (fun j => g (j + 1)) k
      (by simp only [List.length_cons] at hk; omega)
      (fun j hj => by
        obtain ⟨a, b⟩ := hpre (j + 1) (by omega)
        rw [List.getElem_cons_succ] at b
        exact ⟨a, b⟩)
      (by rw [List.getElem_cons_succ] at he; exact he) (i + 1)
    have hs' : (p 0 == stop) = false := by simpa using hs
    rw [List.getElem_cons_zero] at h0
    simp only [Nat.zero_add] at ih h0
    simp only [scanUntil, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, hs', Bool.false_eq_true,
      ite_false, ih]

/-- `scanUntil` with a closure that keeps no state and answers `pr x` on every element `x`:
    `true` and the position just after the first element whose answer is `stop`, or `false` and
    the position just after the last element (positions counted from `i`). -/
theorem scanUntil_pred {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (pr : T → Bool)
    (f : F) (hp : ∀ x, inst.call_mut f x = ok (pr x, f)) (stop : Bool) (xs : List T) (i : Nat) :
    scanUntil inst stop f xs i =
      match xs.findIdx? (fun x => pr x == stop) with
      | some k => ok (true, i + k + 1)
      | none => ok (false, i + xs.length) := by
  have h := scanUntil_answers inst stop xs (fun k => if h : k < xs.length then pr xs[k] else false)
    (fun _ => f) (fun j hj _ => by simp only [dite_eq_left_of_eq_true (eq_true hj)]; exact hp _) i
  have hfind : (List.range xs.length).find?
      (fun k => (if h : k < xs.length then pr xs[k] else false) == stop) =
      xs.findIdx? (fun x => pr x == stop) :=
    find?_range_eq_findIdx? _ xs _ (fun k hk => by simp only [dite_eq_left_of_eq_true (eq_true hk)])
  simp only [hfind] at h
  exact h

/-- `Iterator::all` on a slice iterator when the closure answers `p j` from the state `g j` at
    each position `j` it is called on, positions counted from the first element not yet yielded:
    `false` and the iterator just after the first element whose answer is `false`, or `true` and
    the iterator at the end of the slice when every answer is `true`. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all_answers
    {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T)
    (p : Nat → Bool) (g : Nat → F)
    (hg : ∀ j (h : j < (it.slice.val.drop it.i).length), (∀ k < j, p k = true) →
      inst.call_mut (g j) (it.slice.val.drop it.i)[j] = ok (p j, g (j + 1))) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all inst it (g 0) =
      match (List.range (it.slice.val.drop it.i).length).find? (fun k => !p k) with
      | some k => ok (false, { it with i := it.i + k + 1 })
      | none => ok (true, { it with i := it.i + (it.slice.val.drop it.i).length }) := by
  have h := scanUntil_answers inst false (it.slice.val.drop it.i) p g
    (fun j hj hpre => hg j hj (fun k hk => by simpa using hpre k hk)) it.i
  simp only [beq_false] at h
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  rw [h]
  cases (List.range (it.slice.val.drop it.i).length).find? (fun k => !p k) <;>
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.not_true, Bool.not_false]

/-- `Iterator::all` on a slice iterator when the closure answers `true` from the state `g j` at
    each position `j < k` (counted from the first element not yet yielded) and its call at
    position `k` fails with `e`: the same failure. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all_fail
    {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T)
    (g : Nat → F) (k : Nat) (hk : k < (it.slice.val.drop it.i).length)
    (hpre : ∀ j (h : j < k), inst.call_mut (g j)
      ((it.slice.val.drop it.i)[j]'(Nat.lt_trans h hk)) = ok (true, g (j + 1)))
    (e : Error) (he : inst.call_mut (g k) (it.slice.val.drop it.i)[k] = fail e) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all inst it (g 0) =
      fail e := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  rw [scanUntil_fail inst false e _ (fun _ => true) g k hk
    (fun j hj => ⟨Bool.true_eq_false.mp.mt (fun h => h), hpre j hj⟩) he it.i, bind_fail]

/-- `Iterator::all` on a slice iterator when the closure answers `true` from the state `g j` at
    each position `j < k` and its call at position `k` does not terminate: it does not
    terminate. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all_div
    {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T)
    (g : Nat → F) (k : Nat) (hk : k < (it.slice.val.drop it.i).length)
    (hpre : ∀ j (h : j < k), inst.call_mut (g j)
      ((it.slice.val.drop it.i)[j]'(Nat.lt_trans h hk)) = ok (true, g (j + 1)))
    (he : inst.call_mut (g k) (it.slice.val.drop it.i)[k] = div) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all inst it (g 0) = div := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  rw [scanUntil_div inst false _ (fun _ => true) g k hk
    (fun j hj => ⟨Bool.true_eq_false.mp.mt (fun h => h), hpre j hj⟩) he it.i, bind_div]

/-- `Iterator::all` on a slice iterator with a closure that keeps no state and answers `pr x` on
    every element `x`: `List.all pr` of the elements not yet yielded, and the iterator just after
    the first element that fails `pr`, or at the end of the slice when none does. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all_pred
    {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (pr : T → Bool) (f : F)
    (hp : ∀ x, inst.call_mut f x = ok (pr x, f)) (it : core.slice.iter.Iter T) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all inst it f =
      match (it.slice.val.drop it.i).findIdx? (fun x => !pr x) with
      | some k => ok (false, { it with i := it.i + k + 1 })
      | none => ok (true, { it with i := it.i + (it.slice.val.drop it.i).length }) := by
  have h := core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all_answers inst it
    (fun k => if h : k < (it.slice.val.drop it.i).length then pr (it.slice.val.drop it.i)[k]
      else false)
    (fun _ => f) (fun j hj _ => by simp only [dite_eq_left_of_eq_true (eq_true hj)]; exact hp _)
  have hfind : (List.range (it.slice.val.drop it.i).length).find?
      (fun k => !(if h : k < (it.slice.val.drop it.i).length then
        pr (it.slice.val.drop it.i)[k] else false)) =
      (it.slice.val.drop it.i).findIdx? (fun x => !pr x) :=
    find?_range_eq_findIdx? _ _ _ (fun k hk => by simp only [dite_eq_left_of_eq_true (eq_true hk)])
  simp only [hfind] at h
  exact h

/-- `Iterator::any` on a slice iterator when the closure answers `p j` from the state `g j` at
    each position `j` it is called on, positions counted from the first element not yet yielded:
    `true` and the iterator just after the first element whose answer is `true`, or `false` and
    the iterator at the end of the slice when every answer is `false`. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any_answers
    {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T)
    (p : Nat → Bool) (g : Nat → F)
    (hg : ∀ j (h : j < (it.slice.val.drop it.i).length), (∀ k < j, p k = false) →
      inst.call_mut (g j) (it.slice.val.drop it.i)[j] = ok (p j, g (j + 1))) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst it (g 0) =
      match (List.range (it.slice.val.drop it.i).length).find? p with
      | some k => ok (true, { it with i := it.i + k + 1 })
      | none => ok (false, { it with i := it.i + (it.slice.val.drop it.i).length }) := by
  have h := scanUntil_answers inst true (it.slice.val.drop it.i) p g
    (fun j hj hpre => hg j hj (fun k hk => by simpa using hpre k hk)) it.i
  simp only [beq_true] at h
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  rw [h]
  cases (List.range (it.slice.val.drop it.i).length).find? p <;>
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]

/-- `Iterator::any` on a slice iterator when the closure answers `false` from the state `g j` at
    each position `j < k` (counted from the first element not yet yielded) and its call at
    position `k` fails with `e`: the same failure. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any_fail
    {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T)
    (g : Nat → F) (k : Nat) (hk : k < (it.slice.val.drop it.i).length)
    (hpre : ∀ j (h : j < k), inst.call_mut (g j)
      ((it.slice.val.drop it.i)[j]'(Nat.lt_trans h hk)) = ok (false, g (j + 1)))
    (e : Error) (he : inst.call_mut (g k) (it.slice.val.drop it.i)[k] = fail e) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst it (g 0) =
      fail e := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  rw [scanUntil_fail inst true e _ (fun _ => false) g k hk
    (fun j hj => ⟨Bool.false_ne_true, hpre j hj⟩) he it.i, bind_fail]

/-- `Iterator::any` on a slice iterator when the closure answers `false` from the state `g j` at
    each position `j < k` and its call at position `k` does not terminate: it does not
    terminate. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any_div
    {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T)
    (g : Nat → F) (k : Nat) (hk : k < (it.slice.val.drop it.i).length)
    (hpre : ∀ j (h : j < k), inst.call_mut (g j)
      ((it.slice.val.drop it.i)[j]'(Nat.lt_trans h hk)) = ok (false, g (j + 1)))
    (he : inst.call_mut (g k) (it.slice.val.drop it.i)[k] = div) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst it (g 0) = div := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  rw [scanUntil_div inst true _ (fun _ => false) g k hk
    (fun j hj => ⟨Bool.false_ne_true, hpre j hj⟩) he it.i, bind_div]

/-- `Iterator::any` on a slice iterator with a closure that keeps no state and answers `pr x` on
    every element `x`: `List.any pr` of the elements not yet yielded, and the iterator just after
    the first element that satisfies `pr`, or at the end of the slice when none does. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any_pred
    {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (pr : T → Bool) (f : F)
    (hp : ∀ x, inst.call_mut f x = ok (pr x, f)) (it : core.slice.iter.Iter T) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst it f =
      match (it.slice.val.drop it.i).findIdx? pr with
      | some k => ok (true, { it with i := it.i + k + 1 })
      | none => ok (false, { it with i := it.i + (it.slice.val.drop it.i).length }) := by
  have h := core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any_answers inst it
    (fun k => if h : k < (it.slice.val.drop it.i).length then pr (it.slice.val.drop it.i)[k]
      else false)
    (fun _ => f) (fun j hj _ => by simp only [dite_eq_left_of_eq_true (eq_true hj)]; exact hp _)
  have hfind : (List.range (it.slice.val.drop it.i).length).find?
      (fun k => if h : k < (it.slice.val.drop it.i).length then
        pr (it.slice.val.drop it.i)[k] else false) =
      (it.slice.val.drop it.i).findIdx? pr :=
    find?_range_eq_findIdx? _ _ _ (fun k hk => by simp only [dite_eq_left_of_eq_true (eq_true hk)])
  simp only [hfind] at h
  exact h

/-- `search` when the closure answers `p j` from the state `g j` at each position `j` it is called
    on: `i - k` for the first position `k` whose answer is `true`, `None` when no answer is
    `true`. -/
theorem search_answers {P I : Type} (f : core.ops.function.FnMut P I Bool) :
    ∀ (xs : List I) (p : Nat → Bool) (g : Nat → P),
      (∀ j (h : j < xs.length), (∀ k < j, p k = false) →
        f.call_mut (g j) xs[j] = ok (p j, g (j + 1))) →
      ∀ i, search f (g 0) xs i = ok (((List.range xs.length).find? p).map (fun k => i - k))
  | [], _, _, _, _ => by simp [search]
  | x :: xs, p, g, hg, i => by
    have h0 : f.call_mut (g 0) x = ok (p 0, g 1) :=
      hg 0 (by simp) (fun k hk => absurd hk (Nat.not_lt_zero k))
    rw [List.length_cons, find?_range_succ]
    cases hs : p 0
    · have ih := search_answers f xs (fun k => p (k + 1)) (fun k => g (k + 1))
        (fun j hj hpre => by
          have h1 := hg (j + 1) (by simp only [List.length_cons]; omega) (fun k hk => by
            cases k with
            | zero => exact hs
            | succ k => exact hpre k (by omega))
          rw [List.getElem_cons_succ] at h1
          exact h1)
        (i - 1)
      rw [hs] at h0
      simp only [Nat.zero_add] at ih
      simp only [search, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true,
        ite_false, ih]
      cases (List.range xs.length).find? (fun k => p (k + 1)) with
      | none => rfl
      | some k =>
        simp only [Option.map_some, ok.injEq, Option.some.injEq]
        omega
    · rw [hs] at h0
      simp only [search, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, ite_true, Option.map_some,
        Nat.sub_zero]

/-- `search` when the closure answers `false` from the state `g j` at each position `j < k` and
    its call at position `k` fails with `e`: the same failure. -/
theorem search_fail {P I : Type} (f : core.ops.function.FnMut P I Bool) (e : Error) :
    ∀ (xs : List I) (g : Nat → P) (k : Nat) (hk : k < xs.length),
      (∀ j (h : j < k), f.call_mut (g j) (xs[j]'(Nat.lt_trans h hk)) = ok (false, g (j + 1))) →
      f.call_mut (g k) xs[k] = fail e →
      ∀ i, search f (g 0) xs i = fail e
  | [], _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, g, 0, _, _, he, i => by
    rw [List.getElem_cons_zero] at he
    simp only [search, he, bind_fail]
  | x :: xs, g, k + 1, hk, hpre, he, i => by
    have h0 := hpre 0 (Nat.succ_pos k)
    have ih := search_fail f e xs (fun j => g (j + 1)) k
      (by simp only [List.length_cons] at hk; omega)
      (fun j hj => by
        have h1 := hpre (j + 1) (by omega)
        rw [List.getElem_cons_succ] at h1
        exact h1)
      (by rw [List.getElem_cons_succ] at he; exact he) (i - 1)
    rw [List.getElem_cons_zero] at h0
    simp only [Nat.zero_add] at ih h0
    simp only [search, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ite_false,
      ih]

/-- `search` when the closure answers `false` from the state `g j` at each position `j < k` and
    its call at position `k` does not terminate: it does not terminate. -/
theorem search_div {P I : Type} (f : core.ops.function.FnMut P I Bool) :
    ∀ (xs : List I) (g : Nat → P) (k : Nat) (hk : k < xs.length),
      (∀ j (h : j < k), f.call_mut (g j) (xs[j]'(Nat.lt_trans h hk)) = ok (false, g (j + 1))) →
      f.call_mut (g k) xs[k] = div →
      ∀ i, search f (g 0) xs i = div
  | [], _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, g, 0, _, _, he, i => by
    rw [List.getElem_cons_zero] at he
    simp only [search, he, bind_div]
  | x :: xs, g, k + 1, hk, hpre, he, i => by
    have h0 := hpre 0 (Nat.succ_pos k)
    have ih := search_div f xs (fun j => g (j + 1)) k
      (by simp only [List.length_cons] at hk; omega)
      (fun j hj => by
        have h1 := hpre (j + 1) (by omega)
        rw [List.getElem_cons_succ] at h1
        exact h1)
      (by rw [List.getElem_cons_succ] at he; exact he) (i - 1)
    rw [List.getElem_cons_zero] at h0
    simp only [Nat.zero_add] at ih h0
    simp only [search, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ite_false,
      ih]

/-- `k` calls of the slice iterator's `next` from `it`: the first `k` elements not yet yielded
    (all of them when fewer remain). -/
theorem items_slice {T : Type} :
    ∀ (k : Nat) (it : core.slice.iter.Iter T),
      items core.slice.iter.IteratorSliceIter.next k it = ok ((it.slice.val.drop it.i).take k)
  | 0, _ => by simp [items]
  | k + 1, it => by
    by_cases h : it.i < it.slice.val.length
    · have hn : core.slice.iter.IteratorSliceIter.next it =
          ok (some it.slice.val[it.i], { it with i := it.i + 1 }) := by
        unfold core.slice.iter.IteratorSliceIter.next
        have h' : it.i < (it.slice.len : Nat) := by rw [Slice.len_val]; exact h
        rw [dite_eq_left_of_eq_true (eq_true h')]
        rfl
      simp only [items, hn, bind_ok, Aeneas.Std.uncurry_apply_pair, items_slice k]
      rw [List.drop_eq_getElem_cons h]
      rfl
    · have hn : core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
        unfold core.slice.iter.IteratorSliceIter.next
        have h' : ¬ it.i < (it.slice.len : Nat) := by rw [Slice.len_val]; exact h
        rw [dite_eq_right_of_eq_false (eq_false h')]
      simp only [items, hn, bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl

/-- `k` calls of the slice iterator's `next_back` from `it`, when at least `k` elements remain:
    the slice shortened by its last `k` elements, the position `i` unchanged. -/
theorem back_slice {T : Type} :
    ∀ (k : Nat) (it : core.slice.iter.Iter T), k ≤ it.slice.val.length - it.i →
      ∃ it1, back core.slice.iter.IteratorSliceIter.next_back k it = ok it1 ∧
        it1.slice.val = it.slice.val.take (it.slice.val.length - k) ∧ it1.i = it.i
  | 0, it, _ => ⟨it, rfl, by simp, rfl⟩
  | k + 1, it, h => by
    have hi : it.i < it.slice.val.length := by omega
    obtain ⟨x, it', hnb, hs, hi'⟩ : ∃ x it', core.slice.iter.IteratorSliceIter.next_back it =
        ok (some x, it') ∧
        it'.slice.val = it.slice.val.take (it.slice.val.length - 1) ∧ it'.i = it.i := by
      unfold core.slice.iter.IteratorSliceIter.next_back
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact ⟨_, _, rfl, by simp only [Slice.from_val], rfl⟩
    have hl : it'.slice.val.length = it.slice.val.length - 1 := by
      rw [hs, List.length_take]; omega
    obtain ⟨it1, hb, hs1, hi1⟩ := back_slice k it' (by rw [hl, hi']; omega)
    refine ⟨it1, ?_, ?_, ?_⟩
    · simp only [back, hnb, bind_ok, Aeneas.Std.uncurry_apply_pair]; exact hb
    · rw [hs1, hl, hs, List.take_take]; congr 1; omega
    · rw [hi1, hi']

/-- `Iterator::rposition` on a slice iterator with the slice iterator's own `next` and `next_back`
    (the instances the translated code passes), when the closure answers `p j` from the state
    `g j` at each position `j` it is called on, positions counted from the last element not yet
    yielded: the index, counted from the first element not yet yielded, of the first element from
    the end whose answer is `true`, and the iterator whose slice ends just before that element; or
    `None` and the iterator whose slice ends at its position `i` when no answer is `true`. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition_answers
    {T P : Type} (fnInst : core.ops.function.FnMut P T Bool)
    (esInst : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T) T)
    (deInst : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T) T)
    (hnext : esInst.iteratorInst.next = core.slice.iter.IteratorSliceIter.next)
    (hback : deInst.next_back = core.slice.iter.IteratorSliceIter.next_back)
    (it : core.slice.iter.Iter T) (p : Nat → Bool) (g : Nat → P)
    (hg : ∀ j (h : j < (it.slice.val.drop it.i).reverse.length), (∀ k < j, p k = false) →
      fnInst.call_mut (g j) (it.slice.val.drop it.i).reverse[j] = ok (p j, g (j + 1))) :
    ∃ it1 : core.slice.iter.Iter T, it1.i = it.i ∧
      match (List.range (it.slice.val.drop it.i).length).find? p with
      | some k =>
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition fnInst esInst
          deInst it (g 0) =
          ok (some ⟨BitVec.ofNat _ ((it.slice.val.drop it.i).length - 1 - k)⟩, it1) ∧
        it1.slice.val = it.slice.val.take (it.i + ((it.slice.val.drop it.i).length - 1 - k))
      | none =>
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition fnInst esInst
          deInst it (g 0) = ok (none, it1) ∧
        it1.slice.val = it.slice.val.take it.i := by
  have hitems : items esInst.iteratorInst.next (it.slice.len.val - it.i) it =
      ok (it.slice.val.drop it.i) := by
    rw [hnext, Slice.len_val, items_slice,
      List.take_of_length_le (by rw [List.length_drop])]
  have hs := search_answers fnInst (it.slice.val.drop it.i).reverse p g hg
    ((it.slice.val.drop it.i).length - 1)
  rw [List.length_reverse] at hs
  have hn : (it.slice.val.drop it.i).length = it.slice.val.length - it.i := List.length_drop
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
  simp only [hitems, bind_ok, hs, hback]
  cases hf : (List.range (it.slice.val.drop it.i).length).find? p with
  | none =>
    obtain ⟨it1, hb, hs1, hi1⟩ := back_slice (it.slice.val.drop it.i).length it (by omega)
    refine ⟨it1, hi1, ?_, ?_⟩
    · simp only [Option.map_none, hb, bind_ok]
    · rw [hs1]
      by_cases hle : it.i ≤ it.slice.val.length
      · congr 1; omega
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  | some k =>
    have hk : k < (it.slice.val.drop it.i).length :=
      List.mem_range.mp (List.mem_of_find?_eq_some hf)
    obtain ⟨it1, hb, hs1, hi1⟩ := back_slice (k + 1) it (by omega)
    have hc : (it.slice.val.drop it.i).length - ((it.slice.val.drop it.i).length - 1 - k) =
        k + 1 := by omega
    refine ⟨it1, hi1, ?_, ?_⟩
    · simp only [Option.map_some, hc, hb, bind_ok]
    · rw [hs1]; congr 1; omega

/-- `Iterator::rposition` on a slice iterator with the slice iterator's own `next`, when the
    closure answers `false` from the state `g j` at each position `j < k` (counted from the last
    element not yet yielded) and its call at position `k` fails with `e`: the same failure. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition_fail
    {T P : Type} (fnInst : core.ops.function.FnMut P T Bool)
    (esInst : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T) T)
    (deInst : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T) T)
    (hnext : esInst.iteratorInst.next = core.slice.iter.IteratorSliceIter.next)
    (it : core.slice.iter.Iter T) (g : Nat → P) (k : Nat)
    (hk : k < (it.slice.val.drop it.i).reverse.length)
    (hpre : ∀ j (h : j < k), fnInst.call_mut (g j)
      ((it.slice.val.drop it.i).reverse[j]'(Nat.lt_trans h hk)) = ok (false, g (j + 1)))
    (e : Error) (he : fnInst.call_mut (g k) (it.slice.val.drop it.i).reverse[k] = fail e) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition fnInst esInst
      deInst it (g 0) = fail e := by
  have hitems : items esInst.iteratorInst.next (it.slice.len.val - it.i) it =
      ok (it.slice.val.drop it.i) := by
    rw [hnext, Slice.len_val, items_slice,
      List.take_of_length_le (by rw [List.length_drop])]
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
  simp only [hitems, bind_ok, search_fail fnInst e _ g k hk hpre he, bind_fail]

/-- `Iterator::rposition` on a slice iterator with the slice iterator's own `next`, when the
    closure answers `false` from the state `g j` at each position `j < k` (counted from the last
    element not yet yielded) and its call at position `k` does not terminate: it does not
    terminate. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition_div
    {T P : Type} (fnInst : core.ops.function.FnMut P T Bool)
    (esInst : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T) T)
    (deInst : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T) T)
    (hnext : esInst.iteratorInst.next = core.slice.iter.IteratorSliceIter.next)
    (it : core.slice.iter.Iter T) (g : Nat → P) (k : Nat)
    (hk : k < (it.slice.val.drop it.i).reverse.length)
    (hpre : ∀ j (h : j < k), fnInst.call_mut (g j)
      ((it.slice.val.drop it.i).reverse[j]'(Nat.lt_trans h hk)) = ok (false, g (j + 1)))
    (he : fnInst.call_mut (g k) (it.slice.val.drop it.i).reverse[k] = div) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition fnInst esInst
      deInst it (g 0) = div := by
  have hitems : items esInst.iteratorInst.next (it.slice.len.val - it.i) it =
      ok (it.slice.val.drop it.i) := by
    rw [hnext, Slice.len_val, items_slice,
      List.take_of_length_le (by rw [List.length_drop])]
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
  simp only [hitems, bind_ok, search_div fnInst _ g k hk hpre he, bind_div]

/-- `Iterator::rposition` on a slice iterator with the slice iterator's own `next` and `next_back`
    and a closure that keeps no state and answers `pr x` on every element `x`: the index, counted
    from the first element not yet yielded, of the last element that satisfies `pr`, and the
    iterator whose slice ends just before that element; or `None` and the iterator whose slice
    ends at its position `i` when no element satisfies `pr`. -/
theorem core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition_pred
    {T P : Type} (fnInst : core.ops.function.FnMut P T Bool)
    (esInst : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T) T)
    (deInst : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T) T)
    (hnext : esInst.iteratorInst.next = core.slice.iter.IteratorSliceIter.next)
    (hback : deInst.next_back = core.slice.iter.IteratorSliceIter.next_back)
    (it : core.slice.iter.Iter T) (q : P) (pr : T → Bool)
    (hp : ∀ x, fnInst.call_mut q x = ok (pr x, q)) :
    ∃ it1 : core.slice.iter.Iter T, it1.i = it.i ∧
      match (it.slice.val.drop it.i).reverse.findIdx? pr with
      | some k =>
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition fnInst esInst
          deInst it q =
          ok (some ⟨BitVec.ofNat _ ((it.slice.val.drop it.i).length - 1 - k)⟩, it1) ∧
        it1.slice.val = it.slice.val.take (it.i + ((it.slice.val.drop it.i).length - 1 - k))
      | none =>
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition fnInst esInst
          deInst it q = ok (none, it1) ∧
        it1.slice.val = it.slice.val.take it.i := by
  have h := core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition_answers
    fnInst esInst deInst hnext hback it
    (fun k => if h : k < (it.slice.val.drop it.i).reverse.length then
      pr (it.slice.val.drop it.i).reverse[k] else false)
    (fun _ => q)
    (fun j hj _ => by simp only [dite_eq_left_of_eq_true (eq_true hj)]; exact hp _)
  have hfind : (List.range (it.slice.val.drop it.i).length).find?
      (fun k => if h : k < (it.slice.val.drop it.i).reverse.length then
        pr (it.slice.val.drop it.i).reverse[k] else false) =
      (it.slice.val.drop it.i).reverse.findIdx? pr := by
    rw [show (it.slice.val.drop it.i).length = (it.slice.val.drop it.i).reverse.length from
      List.length_reverse.symm]
    exact find?_range_eq_findIdx? _ _ _
      (fun k hk => by simp only [dite_eq_left_of_eq_true (eq_true hk)])
  simp only [hfind] at h
  exact h

end RustCore
