/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleComposite
public import Interface.Stop
public import Spec.OracleCompositeTotal

/-!
# The composite functions on every input

`Interface.OracleComposite.Refines` states `Layout::row`, `Layout::ring_at`, `membership_len`, the
checked readers `a32`, `u16a`, `u64a`, `u128a` and `facts` (`oracle/composite.rs` :33, :37, :56,
:81–95, :193 under programs/engine/src, program commit 5b65de6c) on the inputs where an offset
fits a `usize` or the data holds the bytes read. `Stops` states the outcome on every other input:
the translation's overflow failure where an offset passes `usize::MAX`, and its index failure
where a read passes the end of the data. Each `…_total` theorem joins the two into one statement
for every input, against the total specification of `Spec/OracleCompositeTotal.lean`.

No extracted body: the extracted code and the proofs that it satisfies `Refines` and `Stops` are
kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleCompositeTotal
open Interface.OracleComposite

/-- The outcome of the composite functions outside the premises of `Refines`: an offset above
    `usize::MAX` (`row`, `ring_at`, the end offset of a reader) fails with `integerOverflow`; a
    descriptor of fewer than 16 bytes (`membership_len`) and an account shorter than the bytes
    `facts` reads fail with `arrayOutOfBounds`. -/
structure Stops (m : Model) : Prop where
  row : ∀ l r, Usize.max < RealSpec.OracleComposite.row (m.view l) r.val →
    m.row l r = fail .integerOverflow
  ring_at : ∀ l r, Usize.max < RealSpec.OracleComposite.ringAt (m.view l) r.val →
    m.ring_at l r = fail .integerOverflow
  membership_len : ∀ d, d.val.length < 16 → m.membership_len d = fail .arrayOutOfBounds
  a32 : ∀ x p, Usize.max < p.val + 32 → m.a32 x p = fail .integerOverflow
  u16a : ∀ x p, Usize.max < p.val + 2 → m.u16a x p = fail .integerOverflow
  u64a : ∀ x p, Usize.max < p.val + 8 → m.u64a x p = fail .integerOverflow
  u128a : ∀ x p, Usize.max < p.val + 16 → m.u128a x p = fail .integerOverflow
  facts : ∀ s, s.val.length < RealSpec.OracleComposite.factsLen (vals s) →
    m.facts s = fail .arrayOutOfBounds

theorem vals_length (x : Slice Std.U8) : (vals x).length = x.val.length := by
  simp [vals]

theorem slice_vals (x : Slice Std.U8) (p n : Nat) :
    (x.val.slice p (p + n)).map (·.val) = RealSpec.OracleComposite.bytes (vals x) p n := by
  simp [RealSpec.OracleComposite.bytes, vals, List.slice, List.map_take, List.map_drop]

theorem leValue_eq : ∀ l : List Nat, Interface.leValue l = RealSpec.OracleComposite.leValue l
  | [] => rfl
  | b :: bs => by
    simp only [Interface.leValue, RealSpec.OracleComposite.leValue, leValue_eq bs]

/-- A reader stated with `ReadsAt` refines the specification's `readAt` of the byte values. -/
theorem readsAt_readAt {T E V : Type} {code : E → Nat} {f : T → V} {read : List Std.U8 → V}
    {g : List Nat → V} (hg : ∀ l : List Std.U8, read l = g (l.map (·.val))) {n : Nat}
    {data : Slice Std.U8} {off : Std.Usize} {x : Result (core.result.Result T E)}
    (h : ReadsAt code f read n data off x RealSpec.OracleComposite.BAD) :
    Refines code x f (RealSpec.OracleComposite.readAt g (vals data) off.val n) := by
  have e : RealSpec.OracleComposite.readAt g (vals data) off.val n =
      (if off.val + n ≤ data.val.length then .ok (read (data.val.slice off.val (off.val + n)))
       else .error RealSpec.OracleComposite.BAD) := by
    unfold RealSpec.OracleComposite.readAt
    rw [vals_length, hg, slice_vals]
  rw [e]
  exact h

/-- `Layout::row` on every input: the row start, or `integerOverflow` above `usize::MAX`. -/
theorem row_total {m : Model} (h : Interface.OracleComposite.Refines m)
    (t : Stops m) (l : m.L) (r : Std.Usize) :
    Outcome (·.val) (m.row l r)
      (RealSpec.OracleComposite.rowTotal Usize.max (m.view l) r.val) := by
  by_cases hr : RealSpec.OracleComposite.row (m.view l) r.val ≤ Usize.max
  · rw [RealSpec.OracleComposite.rowTotal_of_le hr]
    exact h.row l r hr
  · rw [RealSpec.OracleComposite.rowTotal_stop (by omega)]
    exact t.row l r (by omega)

/-- `Layout::ring_at` on every input: the ring start, or `integerOverflow` above
    `usize::MAX`. -/
theorem ring_at_total {m : Model} (h : Interface.OracleComposite.Refines m)
    (t : Stops m) (l : m.L) (r : Std.Usize) :
    Outcome (·.val) (m.ring_at l r)
      (RealSpec.OracleComposite.ringAtTotal Usize.max (m.view l) r.val) := by
  by_cases hr : RealSpec.OracleComposite.ringAt (m.view l) r.val ≤ Usize.max
  · rw [RealSpec.OracleComposite.ringAtTotal_of_le hr]
    exact h.ring_at l r hr
  · rw [RealSpec.OracleComposite.ringAtTotal_stop (by omega)]
    exact t.ring_at l r (by omega)

/-- `membership_len` on every input: `membershipLen` on at least 16 bytes, `arrayOutOfBounds`
    below. -/
theorem membership_len_total {m : Model} (h : Interface.OracleComposite.Refines m)
    (t : Stops m) (d : Slice Std.U8) :
    Outcome (·.val) (m.membership_len d)
      (RealSpec.OracleComposite.membershipLenTotal (vals d)) := by
  by_cases hd : 16 ≤ d.val.length
  · rw [RealSpec.OracleComposite.membershipLenTotal_of_le (by rw [vals_length]; exact hd)]
    exact h.membership_len d hd
  · rw [RealSpec.OracleComposite.membershipLenTotal_stop (by rw [vals_length]; omega)]
    exact t.membership_len d (by omega)

/-- `a32` on every input: the 32 bytes at the offset, `InvalidAccountData` past the end of the
    data, `integerOverflow` when the end offset is above `usize::MAX`. -/
theorem a32_total {m : Model} (h : Interface.OracleComposite.Refines m)
    (t : Stops m) (x : Slice Std.U8)
    (p : Std.Usize) :
    Outcome (readR m.code (fun a => a.val.map (·.val))) (m.a32 x p)
      (RealSpec.OracleComposite.readAtTotal Usize.max id (vals x) p.val 32) := by
  by_cases hp : p.val + 32 ≤ Usize.max
  · rw [RealSpec.OracleComposite.readAtTotal_of_le hp]
    exact Outcome.of_refines (readsAt_readAt (fun _ => rfl) (h.a32 x p hp))
  · rw [RealSpec.OracleComposite.readAtTotal_stop (by omega)]
    exact t.a32 x p (by omega)

/-- `u16a` on every input: the little-endian value of the 2 bytes at the offset,
    `InvalidAccountData` past the end of the data, `integerOverflow` when the end offset is above
    `usize::MAX`. -/
theorem u16a_total {m : Model} (h : Interface.OracleComposite.Refines m)
    (t : Stops m) (x : Slice Std.U8)
    (p : Std.Usize) :
    Outcome (readR m.code (·.val)) (m.u16a x p)
      (RealSpec.OracleComposite.readAtTotal Usize.max RealSpec.OracleComposite.leValue (vals x)
        p.val 2) := by
  by_cases hp : p.val + 2 ≤ Usize.max
  · rw [RealSpec.OracleComposite.readAtTotal_of_le hp]
    exact Outcome.of_refines (readsAt_readAt (fun l => leValue_eq _) (h.u16a x p hp))
  · rw [RealSpec.OracleComposite.readAtTotal_stop (by omega)]
    exact t.u16a x p (by omega)

/-- `u64a` on every input: the little-endian value of the 8 bytes at the offset,
    `InvalidAccountData` past the end of the data, `integerOverflow` when the end offset is above
    `usize::MAX`. -/
theorem u64a_total {m : Model} (h : Interface.OracleComposite.Refines m)
    (t : Stops m) (x : Slice Std.U8)
    (p : Std.Usize) :
    Outcome (readR m.code (·.val)) (m.u64a x p)
      (RealSpec.OracleComposite.readAtTotal Usize.max RealSpec.OracleComposite.leValue (vals x)
        p.val 8) := by
  by_cases hp : p.val + 8 ≤ Usize.max
  · rw [RealSpec.OracleComposite.readAtTotal_of_le hp]
    exact Outcome.of_refines (readsAt_readAt (fun l => leValue_eq _) (h.u64a x p hp))
  · rw [RealSpec.OracleComposite.readAtTotal_stop (by omega)]
    exact t.u64a x p (by omega)

/-- `u128a` on every input: the little-endian value of the 16 bytes at the offset,
    `InvalidAccountData` past the end of the data, `integerOverflow` when the end offset is above
    `usize::MAX`. -/
theorem u128a_total {m : Model} (h : Interface.OracleComposite.Refines m)
    (t : Stops m) (x : Slice Std.U8)
    (p : Std.Usize) :
    Outcome (readR m.code (·.val)) (m.u128a x p)
      (RealSpec.OracleComposite.readAtTotal Usize.max RealSpec.OracleComposite.leValue (vals x)
        p.val 16) := by
  by_cases hp : p.val + 16 ≤ Usize.max
  · rw [RealSpec.OracleComposite.readAtTotal_of_le hp]
    exact Outcome.of_refines (readsAt_readAt (fun l => leValue_eq _) (h.u128a x p hp))
  · rw [RealSpec.OracleComposite.readAtTotal_stop (by omega)]
    exact t.u128a x p (by omega)

/-- `facts` on every input: the eleven bytes of `facts` when the account holds the bytes read
    (168 for a composite, 258 otherwise), `arrayOutOfBounds` below. -/
theorem facts_total {m : Model} (h : Interface.OracleComposite.Refines m)
    (t : Stops m) (s : Slice Std.U8) :
    Outcome (fun a => a.val.map (·.val)) (m.facts s)
      (RealSpec.OracleComposite.factsTotal (vals s)) := by
  by_cases hs : RealSpec.OracleComposite.factsLen (vals s) ≤ s.val.length
  · rw [RealSpec.OracleComposite.factsTotal_of_le (by rw [vals_length]; exact hs)]
    exact h.facts s hs
  · rw [RealSpec.OracleComposite.factsTotal_stop (by rw [vals_length]; omega)]
    exact t.facts s (by omega)

end Interface.OracleCompositeTotal
