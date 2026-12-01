/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Liveness
/-!
# The readers of `oracle/liveness.rs` on every input

The readers `u16_at`, `u64_at`, `i64_at`, `u128_at` and `zero` of
`programs/engine/src/oracle/liveness.rs` (the same text at commit 8f7606dd, whose extraction
`Interface/Liveness.lean` describes, and at commit 5b65de6c) on every slice and offset. Inside
the slice each returns the value `Interface.Liveness.Refines` states; outside it the translated
function fails as the Rust code does: `u16_at` with `arrayOutOfBounds` (the element reads `s[o]`
and `s[o + 1]`); `u64_at`, `i64_at` and `u128_at` with `integerOverflow` when the end of the range
(`o + 8`, `o + 16`) passes `usize::MAX`, and with `panic` when the range `s[o..o + 8]`
(`s[o..o + 16]`) passes the end of the slice; `zero` with `panic` when `s[a..b]` is not a range
inside the slice. Nothing in this file is extracted; the instance is proven against the
extraction outside the repository.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.LivenessTotal
open Interface.Liveness

/-- For every slice and offset, each reader of `m` returns the little-endian value of the bytes it
    reads when they are inside the slice, and otherwise fails with the failure of the translated
    Rust code. -/
structure Total (m : Model) : Prop where
  u16_at : ∀ (s : Slice Std.U8) (o : Std.Usize),
    if o.val + 2 ≤ s.val.length then
      ∃ x, m.u16_at s o = ok x ∧ x.val = (s.val[o.val]!).val + 256 * (s.val[o.val + 1]!).val
    else m.u16_at s o = fail .arrayOutOfBounds
  u64_at : ∀ (s : Slice Std.U8) (o : Std.Usize),
    if Usize.max < o.val + 8 then m.u64_at s o = fail .integerOverflow
    else if s.val.length < o.val + 8 then m.u64_at s o = fail .panic
    else ∃ x, m.u64_at s o = ok x ∧ x.val = leNum (s.val.slice o.val (o.val + 8))
  i64_at : ∀ (s : Slice Std.U8) (o : Std.Usize),
    if Usize.max < o.val + 8 then m.i64_at s o = fail .integerOverflow
    else if s.val.length < o.val + 8 then m.i64_at s o = fail .panic
    else ∃ x, m.i64_at s o = ok x ∧ x.bv.toNat = leNum (s.val.slice o.val (o.val + 8))
  u128_at : ∀ (s : Slice Std.U8) (o : Std.Usize),
    if Usize.max < o.val + 16 then m.u128_at s o = fail .integerOverflow
    else if s.val.length < o.val + 16 then m.u128_at s o = fail .panic
    else ∃ x, m.u128_at s o = ok x ∧ x.val = leNum (s.val.slice o.val (o.val + 16))
  zero : ∀ (s : Slice Std.U8) (a b : Std.Usize),
    if a.val ≤ b.val ∧ b.val ≤ s.val.length then
      m.zero s a b = ok ((s.val.slice a.val b.val).all (fun x => decide (x = 0#u8)))
    else m.zero s a b = fail .panic

variable {m : Model}

/-- Inside the slice, `Total` gives the value of `u16_at` that `Interface.Liveness.Refines`
    states. -/
theorem Total.u16_at_inside (h : Total m) (s : Slice Std.U8) (o : Std.Usize)
    (ho : o.val + 2 ≤ s.val.length) :
    ∃ x, m.u16_at s o = ok x ∧ x.val = (s.val[o.val]!).val + 256 * (s.val[o.val + 1]!).val := by
  have hu := h.u16_at s o
  rw [ite_eq_left ho] at hu
  exact hu

/-- Inside the slice, `Total` gives the value of `u64_at` that `Interface.Liveness.Refines`
    states. -/
theorem Total.u64_at_inside (h : Total m) (s : Slice Std.U8) (o : Std.Usize)
    (ho : o.val + 8 ≤ s.val.length) :
    ∃ x, m.u64_at s o = ok x ∧ x.val = leNum (s.val.slice o.val (o.val + 8)) := by
  have hu := h.u64_at s o
  have hl : s.val.length ≤ Usize.max := Slice.length_ineq s
  rw [ite_eq_right (show ¬ Usize.max < o.val + 8 by omega),
    ite_eq_right (show ¬ s.val.length < o.val + 8 by omega)] at hu
  exact hu

/-- Inside the slice, `Total` gives the value of `u128_at` that `Interface.Liveness.Refines`
    states. -/
theorem Total.u128_at_inside (h : Total m) (s : Slice Std.U8) (o : Std.Usize)
    (ho : o.val + 16 ≤ s.val.length) :
    ∃ x, m.u128_at s o = ok x ∧ x.val = leNum (s.val.slice o.val (o.val + 16)) := by
  have hu := h.u128_at s o
  have hl : s.val.length ≤ Usize.max := Slice.length_ineq s
  rw [ite_eq_right (show ¬ Usize.max < o.val + 16 by omega),
    ite_eq_right (show ¬ s.val.length < o.val + 16 by omega)] at hu
  exact hu

/-- Inside the slice, `Total` gives the value of `zero` that `Interface.Liveness.Refines`
    states. -/
theorem Total.zero_inside (h : Total m) (s : Slice Std.U8) (a b : Std.Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    m.zero s a b = ok ((s.val.slice a.val b.val).all (fun x => decide (x = 0#u8))) := by
  have hz := h.zero s a b
  rw [ite_eq_left (show a.val ≤ b.val ∧ b.val ≤ s.val.length from ⟨hab, hb⟩)] at hz
  exact hz

/-- Inside the slice, `Total` gives the value of `i64_at` that `Interface.Liveness.Refines`
    states. -/
theorem Total.i64_at_inside (h : Total m) (s : Slice Std.U8) (o : Std.Usize)
    (ho : o.val + 8 ≤ s.val.length) :
    ∃ x, m.i64_at s o = ok x ∧ x.bv.toNat = leNum (s.val.slice o.val (o.val + 8)) := by
  have hu := h.i64_at s o
  have hl : s.val.length ≤ Usize.max := Slice.length_ineq s
  rw [ite_eq_right (show ¬ Usize.max < o.val + 8 by omega),
    ite_eq_right (show ¬ s.val.length < o.val + 8 by omega)] at hu
  exact hu

/-- Past the end of the slice, below the overflow, `Total` gives the `panic` of `u64_at` that
    `Interface.Liveness.Refines` states. -/
theorem Total.u64_at_short (h : Total m) (s : Slice Std.U8) (o : Std.Usize)
    (hm : o.val + 8 ≤ Usize.max) (hs : s.val.length < o.val + 8) :
    m.u64_at s o = fail .panic := by
  have hu := h.u64_at s o
  rw [ite_eq_right (show ¬ Usize.max < o.val + 8 by omega), ite_eq_left hs] at hu
  exact hu

/-- Past the end of the slice, below the overflow, `Total` gives the `panic` of `i64_at` that
    `Interface.Liveness.Refines` states. -/
theorem Total.i64_at_short (h : Total m) (s : Slice Std.U8) (o : Std.Usize)
    (hm : o.val + 8 ≤ Usize.max) (hs : s.val.length < o.val + 8) :
    m.i64_at s o = fail .panic := by
  have hu := h.i64_at s o
  rw [ite_eq_right (show ¬ Usize.max < o.val + 8 by omega), ite_eq_left hs] at hu
  exact hu

end Interface.LivenessTotal
