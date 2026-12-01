/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Aeneas

/-!
# Shared models of iteration over mutable borrows: `IterMut`, `Iterator::enumerate`,
`Enumerate::next`

The translator gives a function that returns a mutable borrow a backward function as well: it maps
the value given back through the borrow (when the borrow ends) to the new value of what was
borrowed. Its library models `<IterMut<'a, T> as Iterator>::next` that way
(`core.slice.iter.IteratorIterMut.next`), but its record of the `Iterator` trait has a `next` with
no backward function, and its `Iterator::enumerate` and `<Enumerate<I> as Iterator>::next` have
none either. The loop `for (index, value) in out.iter_mut().enumerate() { *value = … }` is
translated against an iterator record whose methods carry these backward functions. This file
supplies that record (`IteratorMut`), `Iterator::enumerate` and `Enumerate::next` over it with their
backward functions, and `<IterMut<'a, T> as Iterator>::all` (a method the trait implementation
of `IterMut` overrides, so the generated implementation names it).

Each model is characterised on every input (one equation per answer of the inner iterator): the
forward part is the documented Rust behaviour, and the same as the translator library's model for
the shared iterator; the backward function gives the value given back to the place it was read
from. The translated `read_u64_array` of the engine (`programs/engine/src/state/accounts.rs:1329`,
program 5b65de6c) uses these models for its loop.

Not established here: the agreement of the models with Rust's standard library, which is tested,
not proven, on the 4,394 calls of `tests/rustcore/vectors_itermut.tsv` (written by `rustc`
1.98.0 from `tests/rustcore/gen_itermut.rs`, compared by `tests/rustcore/CompareIterMut.lean`).
The file does not model a closure that writes through the mutable borrow it receives (the
translated closure type of `all` takes the element by value).
-/

@[expose] public section

namespace RustCore

open Aeneas Aeneas.Std Result

universe u v

/-- The record of the `Iterator` trait (`core::iter::traits::iterator::Iterator`) for an iterator
    whose items are mutable borrows (`Item = &'a mut T`), with the methods the trait
    implementation of `core::slice::iter::IterMut` provides to the translated code: `next`, the
    provided method `enumerate`, and `all`. Each method that borrows has its backward function:
    `next` maps the iterator at the end of the borrow and the value given back for the item
    (`none` when the item was not used) to the iterator with that value written; `enumerate` maps
    the adapter back to the inner iterator; `all` maps the iterator back. The other methods of the
    trait are not represented. -/
structure IteratorMut (Self : Type u) (Item : Type v) where
  /-- `Iterator::next` with its backward function. -/
  next : Self → Result (Option Item × Self × (Self → Option Item → Self))
  /-- `Iterator::enumerate` with its backward function. -/
  enumerate : Self → Result (core.iter.adapters.enumerate.Enumerate Self ×
    (core.iter.adapters.enumerate.Enumerate Self → Self))
  /-- `Iterator::all` with its backward function. -/
  all : {F : Type} → core.ops.function.FnMut F Item Bool → Self → F →
    Result (Bool × Self × (Self → Self))

/-- `Iterator::enumerate` (provided method) on an iterator of mutable borrows: "Creates an
    iterator which gives the current iteration count as well as the next value." The adapter
    holds the iterator and the count 0 (as the translator library's
    `core.iter.traits.iterator.Iterator.enumerate.default`); the backward function gives back the
    inner iterator of the adapter. -/
@[trait_default]
def IteratorMut.enumerate.trait_default {Self : Type u} {Item : Type v}
    (_inst : IteratorMut Self Item) (self : Self) :
    Result (core.iter.adapters.enumerate.Enumerate Self ×
      (core.iter.adapters.enumerate.Enumerate Self → Self)) :=
  ok ({ iter := self, count := 0#usize }, fun e => e.iter)

/-- `<Enumerate<I> as Iterator>::next` over an iterator of mutable borrows: "The iterator returned
    yields pairs `(i, val)`, where `i` is the current index of iteration and `val` is the value
    returned by the iterator." The forward part is the translator library's
    `core.iter.adapters.enumerate.IteratorEnumerate.next`: the inner `next`; on `None` the count
    is kept; on `Some(a)` the pair of the count and `a`, the count increased by one (`usize`
    addition: the failure `integerOverflow` past `usize::MAX`, as Rust's overflow check). The
    backward function gives the item part of the value given back to the inner iterator's backward
    function (the index is a copy, not a borrow). -/
def IteratorEnumerateMut.next {I : Type u} {Item : Type v} (inst : IteratorMut I Item)
    (self : core.iter.adapters.enumerate.Enumerate I) :
    Result (Option (Usize × Item) × core.iter.adapters.enumerate.Enumerate I ×
      (core.iter.adapters.enumerate.Enumerate I → Option (Usize × Item) →
        core.iter.adapters.enumerate.Enumerate I)) := do
  let (opt, iter1, back) ← inst.next self.iter
  match opt with
  | none =>
    ok (none, { iter := iter1, count := self.count },
      fun e o => { e with iter := back e.iter (o.map Prod.snd) })
  | some a => do
    let count1 ← self.count + 1#usize
    ok (some (self.count, a), { iter := iter1, count := count1 },
      fun e o => { e with iter := back e.iter (o.map Prod.snd) })

/-- Calls the closure on the elements in order, threading its state, until it answers `false`.
    Returns whether every element read was accepted and the position just after the last element
    read, counted from `i`. -/
def allScan {T : Type u} {F : Type} (inst : core.ops.function.FnMut F T Bool) (f : F) :
    List T → Nat → Result (Bool × Nat)
  | [], i => ok (true, i)
  | x :: xs, i => do
    let (b, f1) ← inst.call_mut f x
    if b then allScan inst f1 xs (i + 1) else ok (false, i + 1)

/-- `<IterMut<'a, T> as Iterator>::all` (the method of the trait implementation of `IterMut`,
    `core/src/slice/iter/macros.rs`): "Tests if every element of the iterator matches a predicate.
    … `all()` is short-circuiting; in other words, it will stop processing as soon as it finds a
    `false` … An empty iterator returns `true`." Reads the elements not yet yielded; the iterator
    is left just after the last element read. The closure receives each element by value (the
    translated closure type has no backward function), so every element is given back unchanged:
    the backward function is the identity. -/
def core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all {T : Type u}
    {F : Type} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.IterMut T)
    (f : F) :
    Result (Bool × core.slice.iter.IterMut T × (core.slice.iter.IterMut T →
      core.slice.iter.IterMut T)) := do
  let (b, i) ← allScan inst f (it.slice.val.drop it.i) it.i
  ok (b, { it with i := i }, fun it1 => it1)

/-! ## Characterisation -/

/-- `enumerate` starts the adapter at count 0 on the iterator; its backward function reads the
    inner iterator. -/
theorem IteratorMut.enumerate.trait_default_eq {Self : Type u} {Item : Type v}
    (inst : IteratorMut Self Item) (self : Self) :
    IteratorMut.enumerate.trait_default inst self =
      ok ({ iter := self, count := 0#usize }, fun e => e.iter) :=
  rfl

/-- `Enumerate::next` when the inner iterator has no element left: `None`, the count kept. -/
theorem IteratorEnumerateMut.next_none {I : Type u} {Item : Type v} (inst : IteratorMut I Item)
    (self : core.iter.adapters.enumerate.Enumerate I) (iter1 : I)
    (back : I → Option Item → I) (h : inst.next self.iter = ok (none, iter1, back)) :
    IteratorEnumerateMut.next inst self =
      ok (none, { iter := iter1, count := self.count },
        fun e o => { e with iter := back e.iter (o.map Prod.snd) }) := by
  simp only [IteratorEnumerateMut.next, h, bind_ok]
  rfl

/-- `Enumerate::next` when the inner iterator yields `a` and the count increased by one is
    `count1` (the translator library's checked `usize` addition): the pair of the count and `a`,
    the adapter at `count1`. -/
theorem IteratorEnumerateMut.next_some {I : Type u} {Item : Type v} (inst : IteratorMut I Item)
    (self : core.iter.adapters.enumerate.Enumerate I) (a : Item) (iter1 : I)
    (back : I → Option Item → I) (h : inst.next self.iter = ok (some a, iter1, back))
    (count1 : Usize) (hc : self.count + 1#usize = ok count1) :
    IteratorEnumerateMut.next inst self =
      ok (some (self.count, a), { iter := iter1, count := count1 },
        fun e o => { e with iter := back e.iter (o.map Prod.snd) }) := by
  simp only [IteratorEnumerateMut.next, h, bind_ok, hc]
  rfl

/-- `Enumerate::next` when the inner iterator yields an element and the checked addition of one
    to the count fails (at `usize::MAX`): the same failure. -/
theorem IteratorEnumerateMut.next_fail {I : Type u} {Item : Type v}
    (inst : IteratorMut I Item) (self : core.iter.adapters.enumerate.Enumerate I) (a : Item)
    (iter1 : I) (back : I → Option Item → I)
    (h : inst.next self.iter = ok (some a, iter1, back)) (e : Error)
    (hc : self.count + 1#usize = fail e) :
    IteratorEnumerateMut.next inst self = fail e := by
  simp only [IteratorEnumerateMut.next, h, bind_ok, hc, bind_fail]
  rfl

/-- `Enumerate::next` when the inner iterator's `next` fails: the same failure. -/
theorem IteratorEnumerateMut.next_inner_fail {I : Type u} {Item : Type v}
    (inst : IteratorMut I Item) (self : core.iter.adapters.enumerate.Enumerate I) (e : Error)
    (h : inst.next self.iter = fail e) :
    IteratorEnumerateMut.next inst self = fail e := by
  simp only [IteratorEnumerateMut.next, h, bind_fail]

/-- `Enumerate::next` when the inner iterator's `next` does not terminate: it does not
    terminate. -/
theorem IteratorEnumerateMut.next_inner_div {I : Type u} {Item : Type v}
    (inst : IteratorMut I Item) (self : core.iter.adapters.enumerate.Enumerate I)
    (h : inst.next self.iter = div) :
    IteratorEnumerateMut.next inst self = div := by
  simp only [IteratorEnumerateMut.next, h, bind_div]

/-- The backward function of `Enumerate::next` writes through the inner iterator's backward
    function the item part of the value given back, and keeps the count of the adapter given. -/
theorem IteratorEnumerateMut.back_apply {I : Type u} {Item : Type v}
    (back : I → Option Item → I) (e : core.iter.adapters.enumerate.Enumerate I)
    (o : Option (Usize × Item)) :
    (fun (e : core.iter.adapters.enumerate.Enumerate I) (o : Option (Usize × Item)) =>
      { e with iter := back e.iter (o.map Prod.snd) }) e o =
      { iter := back e.iter (o.map Prod.snd), count := e.count } :=
  rfl

/-- With a closure that keeps no state, `allScan` answers whether every element satisfies the
    predicate, and stops after the first element that does not. -/
theorem allScan_val {T : Type u} {F : Type} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (f : F) (hp : ∀ x, inst.call_mut f x = ok (p x, f)) :
    ∀ (xs : List T) (i : Nat), ∃ j, allScan inst f xs i = ok (xs.all p, j)
  | [], i => ⟨i, rfl⟩
  | x :: xs, i => by
    obtain ⟨j, hj⟩ := allScan_val inst p f hp xs (i + 1)
    cases hx : p x
    · exact ⟨i + 1, by simp [allScan, hp, hx]⟩
    · exact ⟨j, by simp [allScan, hp, hx, hj]⟩

/-- `IterMut::all` with a closure that keeps no state: `true` exactly when every element not yet
    yielded satisfies the predicate; the backward function is the identity. -/
theorem core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all_val {T : Type u}
    {F : Type} (inst : core.ops.function.FnMut F T Bool) (p : T → Bool) (f : F)
    (hp : ∀ x, inst.call_mut f x = ok (p x, f)) (it : core.slice.iter.IterMut T) :
    ∃ j, core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all inst it f =
      ok ((it.slice.val.drop it.i).all p, { it with i := j }, fun it1 => it1) := by
  obtain ⟨j, hj⟩ := allScan_val inst p f hp (it.slice.val.drop it.i) it.i
  refine ⟨j, ?_⟩
  simp only [core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all, hj, bind_ok]
  rfl

end RustCore
