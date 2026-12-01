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

Each model is characterised on every input (one equation per answer of the inner iterator; for
`all`, the answer and the iterator returned for every closure, from the closure's answers along
the elements it is called on, or its failure or non-termination): the forward part is the
documented Rust behaviour, and the same as the translator library's model for the shared iterator;
the backward function gives the value given back to the place it was read from. The translated
`read_u64_array` of the engine (`programs/engine/src/state/accounts.rs:1329`, program 5b65de6c)
uses these models for its loop.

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

/-- The record update that `next_none` and `next_some` return as the backward function of
    `Enumerate::next`, applied: the inner iterator's backward function receives the item part of
    the value given back, and the count of the adapter given is kept. The statement is a
    definitional identity of that record update; the backward function `Enumerate::next` returns
    is stated by `next_none` and `next_some`. -/
theorem IteratorEnumerateMut.back_apply {I : Type u} {Item : Type v}
    (back : I → Option Item → I) (e : core.iter.adapters.enumerate.Enumerate I)
    (o : Option (Usize × Item)) :
    (fun (e : core.iter.adapters.enumerate.Enumerate I) (o : Option (Usize × Item)) =>
      { e with iter := back e.iter (o.map Prod.snd) }) e o =
      { iter := back e.iter (o.map Prod.snd), count := e.count } :=
  rfl

/-- With a closure that keeps no state, `allScan` answers whether every element satisfies the
    predicate, and stops after the first element that does not. The position returned is stated by
    `allScan_pred`, and the result for every closure by `allScan_answers`, `allScan_fail` and
    `allScan_div`. -/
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
    yielded satisfies the predicate; the backward function is the identity. The iterator returned
    is stated by `all_pred`, and the result for every closure by `all_answers`, `all_fail` and
    `all_div`. -/
theorem core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all_val {T : Type u}
    {F : Type} (inst : core.ops.function.FnMut F T Bool) (p : T → Bool) (f : F)
    (hp : ∀ x, inst.call_mut f x = ok (p x, f)) (it : core.slice.iter.IterMut T) :
    ∃ j, core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all inst it f =
      ok ((it.slice.val.drop it.i).all p, { it with i := j }, fun it1 => it1) := by
  obtain ⟨j, hj⟩ := allScan_val inst p f hp (it.slice.val.drop it.i) it.i
  refine ⟨j, ?_⟩
  simp only [core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all, hj, bind_ok]
  rfl

/-! ## Characterisation of `allScan` and `IterMut::all` for every closure

As for the shared iterator (`Shared/RustCore/Iter.lean`), the closure's answers are given position
by position along the elements it is called on: `g j` is the state before the call at position `j`
(`g 0` is the state passed in) and `p j` is the answer, the call leaving the state `g (j + 1)`.
Only the calls the model makes are constrained: those up to the first answer `false`. A call that
fails or does not terminate gives the model's result (`_fail`, `_div`). The statements for a
closure that keeps no state (`_pred`) are derived from them. -/

/-- `allScan` when the closure answers `p j` from the state `g j` at each position `j` it is called
    on: `false` and the position just after the first element whose answer is `false`, or `true`
    and the position just after the last element when every answer is `true` (positions counted
    from `i`). -/
theorem allScan_answers {T : Type u} {F : Type} (inst : core.ops.function.FnMut F T Bool) :
    ∀ (xs : List T) (p : Nat → Bool) (g : Nat → F),
      (∀ j (h : j < xs.length), (∀ k < j, p k = true) →
        inst.call_mut (g j) xs[j] = ok (p j, g (j + 1))) →
      ∀ i, allScan inst (g 0) xs i =
        match (List.range xs.length).find? (fun k => !p k) with
        | some k => ok (false, i + k + 1)
        | none => ok (true, i + xs.length)
  | [], _, _, _, i => by simp [allScan]
  | x :: xs, p, g, hg, i => by
    have h0 : inst.call_mut (g 0) x = ok (p 0, g 1) :=
      hg 0 (by simp) (fun k hk => absurd hk (Nat.not_lt_zero k))
    have hr : (List.range (xs.length + 1)).find? (fun k => !p k) =
        if !p 0 then some 0
        else ((List.range xs.length).find? (fun k => !p (k + 1))).map (· + 1) := by
      rw [List.range_succ_eq_map]
      cases h : p 0 <;> simp [List.find?_map, h]
    rw [List.length_cons, hr]
    cases hs : p 0
    · rw [hs] at h0
      simp only [allScan, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true,
        ite_false, Bool.not_false, ite_true]
    · have ih := allScan_answers inst xs (fun k => p (k + 1)) (fun k => g (k + 1))
        (fun j hj hpre => by
          have h1 := hg (j + 1) (by simp only [List.length_cons]; omega) (fun k hk => by
            cases k with
            | zero => exact hs
            | succ k => exact hpre k (by omega))
          rw [List.getElem_cons_succ] at h1
          exact h1)
        (i + 1)
      rw [hs] at h0
      simp only [Nat.zero_add] at ih
      simp only [allScan, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, ite_true, Bool.not_true,
        Bool.false_eq_true, ite_false, ih]
      cases (List.range xs.length).find? (fun k => !p (k + 1)) with
      | none =>
        simp only [Option.map_none, ok.injEq, Prod.mk.injEq, true_and]
        omega
      | some k =>
        simp only [Option.map_some, ok.injEq, Prod.mk.injEq, true_and]
        omega

/-- `allScan` when the closure answers `true` from the state `g j` at each position `j < k` and
    its call at position `k` fails with `e`: the same failure. -/
theorem allScan_fail {T : Type u} {F : Type} (inst : core.ops.function.FnMut F T Bool)
    (e : Error) :
    ∀ (xs : List T) (g : Nat → F) (k : Nat) (hk : k < xs.length),
      (∀ j (h : j < k),
        inst.call_mut (g j) (xs[j]'(Nat.lt_trans h hk)) = ok (true, g (j + 1))) →
      inst.call_mut (g k) xs[k] = fail e →
      ∀ i, allScan inst (g 0) xs i = fail e
  | [], _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, g, 0, _, _, he, i => by
    rw [List.getElem_cons_zero] at he
    simp only [allScan, he, bind_fail]
  | x :: xs, g, k + 1, hk, hpre, he, i => by
    have h0 := hpre 0 (Nat.succ_pos k)
    have ih := allScan_fail inst e xs (fun j => g (j + 1)) k
      (by simp only [List.length_cons] at hk; omega)
      (fun j hj => by
        have h1 := hpre (j + 1) (by omega)
        rw [List.getElem_cons_succ] at h1
        exact h1)
      (by rw [List.getElem_cons_succ] at he; exact he) (i + 1)
    rw [List.getElem_cons_zero] at h0
    simp only [Nat.zero_add] at ih h0
    simp only [allScan, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, ite_true, ih]

/-- `allScan` when the closure answers `true` from the state `g j` at each position `j < k` and
    its call at position `k` does not terminate: it does not terminate. -/
theorem allScan_div {T : Type u} {F : Type} (inst : core.ops.function.FnMut F T Bool) :
    ∀ (xs : List T) (g : Nat → F) (k : Nat) (hk : k < xs.length),
      (∀ j (h : j < k),
        inst.call_mut (g j) (xs[j]'(Nat.lt_trans h hk)) = ok (true, g (j + 1))) →
      inst.call_mut (g k) xs[k] = div →
      ∀ i, allScan inst (g 0) xs i = div
  | [], _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, g, 0, _, _, he, i => by
    rw [List.getElem_cons_zero] at he
    simp only [allScan, he, bind_div]
  | x :: xs, g, k + 1, hk, hpre, he, i => by
    have h0 := hpre 0 (Nat.succ_pos k)
    have ih := allScan_div inst xs (fun j => g (j + 1)) k
      (by simp only [List.length_cons] at hk; omega)
      (fun j hj => by
        have h1 := hpre (j + 1) (by omega)
        rw [List.getElem_cons_succ] at h1
        exact h1)
      (by rw [List.getElem_cons_succ] at he; exact he) (i + 1)
    rw [List.getElem_cons_zero] at h0
    simp only [Nat.zero_add] at ih h0
    simp only [allScan, h0, bind_ok, Aeneas.Std.uncurry_apply_pair, ite_true, ih]

/-- `allScan` with a closure that keeps no state and answers `pr x` on every element `x`: `false`
    and the position just after the first element that fails `pr`, or `true` and the position
    just after the last element (positions counted from `i`). -/
theorem allScan_pred {T : Type u} {F : Type} (inst : core.ops.function.FnMut F T Bool)
    (pr : T → Bool) (f : F) (hp : ∀ x, inst.call_mut f x = ok (pr x, f)) (xs : List T)
    (i : Nat) :
    allScan inst f xs i =
      match xs.findIdx? (fun x => !pr x) with
      | some k => ok (false, i + k + 1)
      | none => ok (true, i + xs.length) := by
  have h := allScan_answers inst xs (fun k => if h : k < xs.length then pr xs[k] else false)
    (fun _ => f) (fun j hj _ => by simp only [dite_eq_left_of_eq_true (eq_true hj)]; exact hp _) i
  have key : ∀ (ys : List T) (r : Nat → Bool), (∀ k (h : k < ys.length), r k = !pr ys[k]) →
      (List.range ys.length).find? r = ys.findIdx? (fun x => !pr x) := by
    intro ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro r hr
      have h0 : r 0 = !pr y := hr 0 (by simp)
      have ih' := ih (fun k => r (k + 1)) (fun k hk => by
        have h1 := hr (k + 1) (by simp only [List.length_cons]; omega)
        rw [List.getElem_cons_succ] at h1
        exact h1)
      rw [List.length_cons, List.range_succ_eq_map, List.findIdx?_cons, ← h0]
      cases h1 : r 0
      · simp only [List.find?_cons, h1, List.find?_map, Function.comp_def, Nat.succ_eq_add_one,
          ih', Bool.false_eq_true, ite_false]
      · simp only [List.find?_cons, h1, ite_true]
  have hfind : (List.range xs.length).find?
      (fun k => !(if h : k < xs.length then pr xs[k] else false)) =
      xs.findIdx? (fun x => !pr x) :=
    key xs _ (fun k hk => by simp only [dite_eq_left_of_eq_true (eq_true hk)])
  simp only [hfind] at h
  exact h

/-- `IterMut::all` when the closure answers `p j` from the state `g j` at each position `j` it is
    called on, positions counted from the first element not yet yielded: `false` and the iterator
    just after the first element whose answer is `false`, or `true` and the iterator at the end of
    the slice when every answer is `true`; the backward function is the identity. -/
theorem core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all_answers
    {T : Type u} {F : Type} (inst : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.IterMut T) (p : Nat → Bool) (g : Nat → F)
    (hg : ∀ j (h : j < (it.slice.val.drop it.i).length), (∀ k < j, p k = true) →
      inst.call_mut (g j) (it.slice.val.drop it.i)[j] = ok (p j, g (j + 1))) :
    core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all inst it (g 0) =
      match (List.range (it.slice.val.drop it.i).length).find? (fun k => !p k) with
      | some k => ok (false, { it with i := it.i + k + 1 }, fun it1 => it1)
      | none =>
        ok (true, { it with i := it.i + (it.slice.val.drop it.i).length }, fun it1 => it1) := by
  have h := allScan_answers inst (it.slice.val.drop it.i) p g hg it.i
  unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all
  rw [h]
  cases (List.range (it.slice.val.drop it.i).length).find? (fun k => !p k) <;>
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]

/-- `IterMut::all` when the closure answers `true` from the state `g j` at each position `j < k`
    (counted from the first element not yet yielded) and its call at position `k` fails with `e`:
    the same failure. -/
theorem core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all_fail {T : Type u}
    {F : Type} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.IterMut T)
    (g : Nat → F) (k : Nat) (hk : k < (it.slice.val.drop it.i).length)
    (hpre : ∀ j (h : j < k), inst.call_mut (g j)
      ((it.slice.val.drop it.i)[j]'(Nat.lt_trans h hk)) = ok (true, g (j + 1)))
    (e : Error) (he : inst.call_mut (g k) (it.slice.val.drop it.i)[k] = fail e) :
    core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all inst it (g 0) =
      fail e := by
  unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all
  rw [allScan_fail inst e _ g k hk hpre he it.i, bind_fail]

/-- `IterMut::all` when the closure answers `true` from the state `g j` at each position `j < k`
    and its call at position `k` does not terminate: it does not terminate. -/
theorem core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all_div {T : Type u}
    {F : Type} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.IterMut T)
    (g : Nat → F) (k : Nat) (hk : k < (it.slice.val.drop it.i).length)
    (hpre : ∀ j (h : j < k), inst.call_mut (g j)
      ((it.slice.val.drop it.i)[j]'(Nat.lt_trans h hk)) = ok (true, g (j + 1)))
    (he : inst.call_mut (g k) (it.slice.val.drop it.i)[k] = div) :
    core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all inst it (g 0) = div := by
  unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all
  rw [allScan_div inst _ g k hk hpre he it.i, bind_div]

/-- `IterMut::all` with a closure that keeps no state and answers `pr x` on every element `x`:
    `List.all pr` of the elements not yet yielded, the iterator just after the first element that
    fails `pr` or at the end of the slice when none does, and the identity backward function. -/
theorem core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all_pred {T : Type u}
    {F : Type} (inst : core.ops.function.FnMut F T Bool) (pr : T → Bool) (f : F)
    (hp : ∀ x, inst.call_mut f x = ok (pr x, f)) (it : core.slice.iter.IterMut T) :
    core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all inst it f =
      match (it.slice.val.drop it.i).findIdx? (fun x => !pr x) with
      | some k => ok (false, { it with i := it.i + k + 1 }, fun it1 => it1)
      | none =>
        ok (true, { it with i := it.i + (it.slice.val.drop it.i).length }, fun it1 => it1) := by
  unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all
  rw [allScan_pred inst pr f hp (it.slice.val.drop it.i) it.i]
  cases (it.slice.val.drop it.i).findIdx? (fun x => !pr x) <;>
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]

end RustCore
