/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Shared.RustCore.Basic

/-!
# Shared models of the comparisons of Rust `core::cmp`, `core::tuple` and `core::array`

Equality and ordering of tuples, slices and arrays, built from the comparison of their
elements. Each comparison of elements is a call to the instance the caller passes, so a model
returns whatever these calls return, failures included. The characterisations state the result
when every comparison of elements succeeds.
-/

@[expose] public section

namespace RustCore

open Aeneas Aeneas.Std Result

/-- `impl PartialEq for Ordering` (derived): two orderings are equal when they are the same
    variant. -/
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq (a b : Ordering) : Result Bool :=
  ok (decide (a = b))

/-- `impl PartialEq for (U, T)`, `eq`: the fields are compared from left to right with `==`, and
    the comparison stops at the first field that differs. -/
def Pair.Insts.CoreCmpPartialEqPair.eq {U : Type _} {T : Type _}
    (cmpPartialEqInst : core.cmp.PartialEq U U) (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
    (U × T) → (U × T) → Result Bool
  | (a0, a1), (b0, b1) => do
    let e0 ← cmpPartialEqInst.eq a0 b0
    if e0 then cmpPartialEqInst1.eq a1 b1 else ok false

/-- `impl PartialEq for (U, T)`, `ne`: the fields are compared from left to right with `!=`, and
    the comparison stops at the first field that differs. -/
def Pair.Insts.CoreCmpPartialEqPair.ne {U : Type _} {T : Type _}
    (cmpPartialEqInst : core.cmp.PartialEq U U) (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
    (U × T) → (U × T) → Result Bool
  | (a0, a1), (b0, b1) => do
    let n0 ← cmpPartialEqInst.ne a0 b0
    if n0 then ok true else cmpPartialEqInst1.ne a1 b1

/-- `impl PartialEq for (V, U, T)`, `ne`: the fields are compared from left to right with `!=`,
    and the comparison stops at the first field that differs. -/
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne {V : Type _} {U : Type _} {T : Type _}
    (cmpPartialEqInst : core.cmp.PartialEq V V) (cmpPartialEqInst1 : core.cmp.PartialEq U U)
    (cmpPartialEqInst2 : core.cmp.PartialEq T T) : (V × U × T) → (V × U × T) → Result Bool
  | (a0, a1, a2), (b0, b1, b2) => do
    let n0 ← cmpPartialEqInst.ne a0 b0
    if n0 then ok true else do
      let n1 ← cmpPartialEqInst1.ne a1 b1
      if n1 then ok true else cmpPartialEqInst2.ne a2 b2

/-- `impl Default for (U, T)`: each field takes the default value of its type. -/
def Pair.Insts.CoreDefaultDefault.default {U : Type _} {T : Type _}
    (defaultDefaultInst : core.default.Default U) (defaultDefaultInst1 : core.default.Default T) :
    Result (U × T) := do
  let a ← defaultDefaultInst.default
  let b ← defaultDefaultInst1.default
  ok (a, b)

/-- Element-wise equality of two lists through a `PartialEq` instance, stopping at the first
    unequal pair; lists of different lengths are unequal. -/
def listEqBy {T : Type _} {U : Type _} (inst : core.cmp.PartialEq T U) :
    List T → List U → Result Bool
  | [], [] => ok true
  | x :: xs, y :: ys => do
    let b ← inst.eq x y
    if b then listEqBy inst xs ys else ok false
  | _, _ => ok false

/-- `impl PartialEq<[U; N]> for [T]`, `eq`: a slice equals an array when they have the same
    length and their elements are pairwise equal. -/
def Slice.Insts.CoreCmpPartialEqArray.eq {T : Type _} {U : Type _} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  if s.val.length = a.val.length then listEqBy cmpPartialEqInst s.val a.val else ok false

/-- `impl PartialEq<[U; N]> for [T]`, `ne`: the negation of `eq`. -/
def Slice.Insts.CoreCmpPartialEqArray.ne {T : Type _} {U : Type _} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool := do
  let b ← Slice.Insts.CoreCmpPartialEqArray.eq cmpPartialEqInst s a
  ok (!b)

/-- `impl PartialEq<[U; N]> for &[T]`, `eq`: the comparison of the borrowed slice. -/
def Shared0Slice.Insts.CoreCmpPartialEqArray.eq {T : Type _} {U : Type _} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  Slice.Insts.CoreCmpPartialEqArray.eq cmpPartialEqInst s a

/-- Lexicographic comparison of two lists through a comparison of elements: the first pair of
    elements that differ decides, and a strict prefix comes first. -/
def lexCmp {T : Type _} (c : T → T → Result Ordering) : List T → List T → Result Ordering
  | [], [] => ok Ordering.eq
  | [], _ :: _ => ok Ordering.lt
  | _ :: _, [] => ok Ordering.gt
  | x :: xs, y :: ys => do
    let o ← c x y
    match o with
    | Ordering.eq => lexCmp c xs ys
    | Ordering.lt => ok Ordering.lt
    | Ordering.gt => ok Ordering.gt

/-- `impl Ord for [T; N]`: "Implements comparison of arrays lexicographically." -/
def Array.Insts.CoreCmpOrd.cmp {T : Type _} {N : Std.Usize} (cmpOrdInst : core.cmp.Ord T)
    (a b : Array T N) : Result Ordering :=
  lexCmp cmpOrdInst.cmp a.val b.val

/-- `impl Ord for (W, V, U, T)`: the fields are compared from left to right and the first field
    whose comparison is not `Equal` decides (lexicographic order). -/
def TupleWVUT.Insts.CoreCmpOrd.cmp {W V U T : Type _} (cmpOrdInst : core.cmp.Ord W)
    (cmpOrdInst1 : core.cmp.Ord V) (cmpOrdInst2 : core.cmp.Ord U) (cmpOrdInst3 : core.cmp.Ord T)
    (a b : W × V × U × T) : Result Ordering := do
  let c0 ← cmpOrdInst.cmp a.1 b.1
  match c0 with
  | .eq =>
    let c1 ← cmpOrdInst1.cmp a.2.1 b.2.1
    match c1 with
    | .eq =>
      let c2 ← cmpOrdInst2.cmp a.2.2.1 b.2.2.1
      match c2 with
      | .eq => cmpOrdInst3.cmp a.2.2.2 b.2.2.2
      | o => ok o
    | o => ok o
  | o => ok o

/-- The lexicographic order of two lists for a comparison of elements that always answers. -/
def lexOrd {T : Type _} (c : T → T → Ordering) : List T → List T → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (c x y).then (lexOrd c xs ys)

/-! ## Characterisation -/

theorem core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq_val (a b : Ordering) :
    core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b = ok (decide (a = b)) := rfl

theorem Pair.Insts.CoreCmpPartialEqPair.eq_val {U T : Type _} (i0 : core.cmp.PartialEq U U)
    (i1 : core.cmp.PartialEq T T) (a0 b0 : U) (a1 b1 : T) (e0 e1 : Bool)
    (h0 : i0.eq a0 b0 = ok e0) (h1 : i1.eq a1 b1 = ok e1) :
    Pair.Insts.CoreCmpPartialEqPair.eq i0 i1 (a0, a1) (b0, b1) = ok (e0 && e1) := by
  show (do let e ← i0.eq a0 b0; if e then i1.eq a1 b1 else ok false) = _
  rw [h0]
  cases e0 <;> simp [h1]

theorem Pair.Insts.CoreCmpPartialEqPair.ne_val {U T : Type _} (i0 : core.cmp.PartialEq U U)
    (i1 : core.cmp.PartialEq T T) (a0 b0 : U) (a1 b1 : T) (n0 n1 : Bool)
    (h0 : i0.ne a0 b0 = ok n0) (h1 : i1.ne a1 b1 = ok n1) :
    Pair.Insts.CoreCmpPartialEqPair.ne i0 i1 (a0, a1) (b0, b1) = ok (n0 || n1) := by
  show (do let n ← i0.ne a0 b0; if n then ok true else i1.ne a1 b1) = _
  rw [h0]
  cases n0 <;> simp [h1]

theorem TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne_val {V U T : Type _}
    (i0 : core.cmp.PartialEq V V) (i1 : core.cmp.PartialEq U U) (i2 : core.cmp.PartialEq T T)
    (a0 b0 : V) (a1 b1 : U) (a2 b2 : T) (n0 n1 n2 : Bool) (h0 : i0.ne a0 b0 = ok n0)
    (h1 : i1.ne a1 b1 = ok n1) (h2 : i2.ne a2 b2 = ok n2) :
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne i0 i1 i2 (a0, a1, a2) (b0, b1, b2) =
      ok (n0 || n1 || n2) := by
  show (do
    let n ← i0.ne a0 b0
    if n then ok true else do
      let m ← i1.ne a1 b1
      if m then ok true else i2.ne a2 b2) = _
  rw [h0]
  cases n0 <;> cases n1 <;> simp [h1, h2]

theorem Pair.Insts.CoreDefaultDefault.default_val {U T : Type _} (i0 : core.default.Default U)
    (i1 : core.default.Default T) (a : U) (b : T) (h0 : i0.default = ok a)
    (h1 : i1.default = ok b) : Pair.Insts.CoreDefaultDefault.default i0 i1 = ok (a, b) := by
  simp [Pair.Insts.CoreDefaultDefault.default, h0, h1]

/-- With an element comparison that always answers, `listEqBy` is: same length, and every pair
    of elements at the same position equal. -/
theorem listEqBy_val {T U : Type _} (inst : core.cmp.PartialEq T U) (e : T → U → Bool)
    (he : ∀ x y, inst.eq x y = ok (e x y)) :
    ∀ (xs : List T) (ys : List U), listEqBy inst xs ys =
      ok (decide (xs.length = ys.length) && (xs.zip ys).all (fun p => e p.1 p.2))
  | [], [] => rfl
  | [], _ :: _ => by simp [listEqBy]
  | _ :: _, [] => by simp [listEqBy]
  | x :: xs, y :: ys => by
    simp only [listEqBy, he, bind_tc_ok]
    cases hxy : e x y
    · simp [hxy]
    · simp [hxy, listEqBy_val inst e he xs ys]

theorem Slice.Insts.CoreCmpPartialEqArray.eq_val {T U : Type _} {N : Std.Usize}
    (inst : core.cmp.PartialEq T U) (e : T → U → Bool) (he : ∀ x y, inst.eq x y = ok (e x y))
    (s : Slice T) (a : Array U N) :
    Slice.Insts.CoreCmpPartialEqArray.eq inst s a =
      ok (decide (s.val.length = a.val.length) &&
        (s.val.zip a.val).all (fun p => e p.1 p.2)) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.eq
  split
  · exact listEqBy_val inst e he s.val a.val
  · rename_i h
    rw [decide_eq_false h, Bool.false_and]

theorem Slice.Insts.CoreCmpPartialEqArray.ne_val {T U : Type _} {N : Std.Usize}
    (inst : core.cmp.PartialEq T U) (e : T → U → Bool) (he : ∀ x y, inst.eq x y = ok (e x y))
    (s : Slice T) (a : Array U N) :
    Slice.Insts.CoreCmpPartialEqArray.ne inst s a =
      ok (!(decide (s.val.length = a.val.length) &&
        (s.val.zip a.val).all (fun p => e p.1 p.2))) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.ne
  rw [Slice.Insts.CoreCmpPartialEqArray.eq_val inst e he]
  simp

theorem Shared0Slice.Insts.CoreCmpPartialEqArray.eq_eq {T U : Type _} {N : Std.Usize}
    (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) :
    Shared0Slice.Insts.CoreCmpPartialEqArray.eq inst s a =
      Slice.Insts.CoreCmpPartialEqArray.eq inst s a := rfl

/-- With a comparison of elements that always answers, `lexCmp` is the lexicographic order. -/
theorem lexCmp_val {T : Type _} (c : T → T → Ordering) :
    ∀ xs ys : List T, lexCmp (fun x y => ok (c x y)) xs ys = ok (lexOrd c xs ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [lexCmp, lexOrd, bind_tc_ok]
    cases c x y <;> simp [Ordering.then, lexCmp_val c xs ys]

theorem Array.Insts.CoreCmpOrd.cmp_val {T : Type _} {N : Std.Usize} (inst : core.cmp.Ord T)
    (c : T → T → Ordering) (hc : ∀ x y, inst.cmp x y = ok (c x y)) (a b : Array T N) :
    Array.Insts.CoreCmpOrd.cmp inst a b = ok (lexOrd c a.val b.val) := by
  unfold Array.Insts.CoreCmpOrd.cmp
  have : inst.cmp = fun x y => ok (c x y) := funext fun x => funext fun y => hc x y
  rw [this]
  exact lexCmp_val c a.val b.val

theorem TupleWVUT.Insts.CoreCmpOrd.cmp_val {W V U T : Type _} (i0 : core.cmp.Ord W)
    (i1 : core.cmp.Ord V) (i2 : core.cmp.Ord U) (i3 : core.cmp.Ord T) (a b : W × V × U × T)
    (c0 c1 c2 c3 : Ordering) (h0 : i0.cmp a.1 b.1 = ok c0) (h1 : i1.cmp a.2.1 b.2.1 = ok c1)
    (h2 : i2.cmp a.2.2.1 b.2.2.1 = ok c2) (h3 : i3.cmp a.2.2.2 b.2.2.2 = ok c3) :
    TupleWVUT.Insts.CoreCmpOrd.cmp i0 i1 i2 i3 a b = ok (c0.then (c1.then (c2.then c3))) := by
  cases c0 <;> cases c1 <;> cases c2 <;>
    simp [TupleWVUT.Insts.CoreCmpOrd.cmp, Ordering.then, h0, h1, h2, h3]

/-! ## The other spellings found in the extractions, equal to the models above -/

theorem TupleWVUT.Insts.CoreCmpOrd.cmp_eq_alt {W V U T : Type _} (i0 : core.cmp.Ord W)
    (i1 : core.cmp.Ord V) (i2 : core.cmp.Ord U) (i3 : core.cmp.Ord T) (a b : W × V × U × T) :
    TupleWVUT.Insts.CoreCmpOrd.cmp i0 i1 i2 i3 a b =
      (match a, b with
      | (a0, a1, a2, a3), (b0, b1, b2, b3) => do
        let c0 ← i0.cmp a0 b0
        match c0 with
        | Ordering.eq => do
          let c1 ← i1.cmp a1 b1
          match c1 with
          | Ordering.eq => do
            let c2 ← i2.cmp a2 b2
            match c2 with
            | Ordering.eq => i3.cmp a3 b3
            | Ordering.lt => ok Ordering.lt
            | Ordering.gt => ok Ordering.gt
          | Ordering.lt => ok Ordering.lt
          | Ordering.gt => ok Ordering.gt
        | Ordering.lt => ok Ordering.lt
        | Ordering.gt => ok Ordering.gt) := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  unfold TupleWVUT.Insts.CoreCmpOrd.cmp
  simp only
  congr 1
  funext c0
  cases c0
  · rfl
  · dsimp only
    congr 1
    funext c1
    cases c1
    · rfl
    · dsimp only
      congr 1
      funext c2
      cases c2 <;> rfl
    · rfl
  · rfl

end RustCore
