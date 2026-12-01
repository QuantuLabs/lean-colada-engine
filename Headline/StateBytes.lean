/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.StateBytes

/-!
# Headline theorems on the extracted byte helpers of `state/orders.rs` and `state/cross.rs`

Headline theorems on the extracted byte helpers of `state/orders.rs` and `state/cross.rs`
(`Interface/StateBytes.lean`): a value written by `put32`, `put64`, `write_array32` or
`write_u64` at an offset inside the data is read back at that offset by `get32`, `get64`,
`read_array32` or `read_u64`.

The theorems take the `Refines` statements of `Interface.StateBytes` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.StateBytes
open Interface Interface.StateBytes

theorem writesAt_length {out out' : Slice Std.U8} {off : Std.Usize} {w : List Std.U8}
    (h : off.val + w.length ≤ out.val.length) (hw : WritesAt out out' off w) :
    out'.val.length = out.val.length := by
  rw [hw]
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem writesAt_slice {out out' : Slice Std.U8} {off : Std.Usize} {w : List Std.U8}
    (h : off.val + w.length ≤ out.val.length) (hw : WritesAt out out' off w) :
    out'.val.slice off.val (off.val + w.length) = w := by
  rw [hw]
  have hi : (out.val.take off.val).length = off.val := by simp only [List.length_take]; omega
  unfold List.slice
  rw [List.append_assoc, List.drop_left' hi, Nat.add_sub_cancel_left, List.take_left' rfl]

variable {m : Model}

/-- A `u64` written by `put64` is read back by `get64`. -/
theorem get64_put64 (hm : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U64)
    (h : off.val + 8 ≤ out.val.length) :
    ∃ out', m.put64 out off v = ok out' ∧ m.get64 out' off = ok (.Ok v) := by
  obtain ⟨out', hput, w, hw8, hwv, hw⟩ := hm.put64 out off v h
  have hl := writesAt_length (by rw [hw8]; exact h) hw
  have hs := writesAt_slice (by rw [hw8]; exact h) hw
  rw [hw8] at hs
  obtain ⟨x, hx, hxv⟩ := hm.get64 out' off (by rw [hl]; exact h)
  refine ⟨out', hput, ?_⟩
  rw [hx, show x = v from UScalar.eq_of_val_eq (by rw [hxv, hs, hwv])]

/-- A `u64` written by `write_u64` is read back by `read_u64`. -/
theorem read_u64_write_u64 (hm : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U64)
    (h : off.val + 8 ≤ out.val.length) :
    ∃ out', m.write_u64 out off v = ok out' ∧ m.read_u64 out' off = ok (.Ok v) := by
  obtain ⟨out', hput, w, hw8, hwv, hw⟩ := hm.write_u64 out off v h
  have hl := writesAt_length (by rw [hw8]; exact h) hw
  have hs := writesAt_slice (by rw [hw8]; exact h) hw
  rw [hw8] at hs
  have hmax : off.val + 8 ≤ Usize.max := le_trans h (Slice.length_ineq out)
  obtain ⟨x, hx, hxv⟩ := (hm.read_u64 out' off hmax).fits (by rw [hl]; exact h)
  have hxv' : x.val = leNum (out'.val.slice off.val (off.val + 8)) := hxv
  refine ⟨out', hput, ?_⟩
  rw [hx, show x = v from UScalar.eq_of_val_eq (by rw [hxv', hs, hwv])]

/-- 32 bytes written by `put32` are read back by `get32`. -/
theorem get32_put32 (hm : Refines m) (out : Slice Std.U8) (off : Std.Usize)
    (v : Array Std.U8 32#usize) (h : off.val + 32 ≤ out.val.length) :
    ∃ out', m.put32 out off v = ok out' ∧ m.get32 out' off = ok (.Ok v) := by
  have hv : v.val.length = 32 := by simp
  obtain ⟨out', hput, hw⟩ := hm.put32 out off v h
  have hl := writesAt_length (by rw [hv]; exact h) hw
  have hs := writesAt_slice (by rw [hv]; exact h) hw
  rw [hv] at hs
  obtain ⟨x, hx, hxv⟩ := hm.get32 out' off (by rw [hl]; exact h)
  refine ⟨out', hput, ?_⟩
  rw [hx, show x = v from Aeneas.Std.Array.ext x v (by rw [hxv, hs])]

/-- 32 bytes written by `write_array32` are read back by `read_array32`. -/
theorem read_array32_write_array32 (hm : Refines m) (out : Slice Std.U8) (off : Std.Usize)
    (v : Array Std.U8 32#usize) (h : off.val + 32 ≤ out.val.length) :
    ∃ out', m.write_array32 out off v = ok out' ∧ m.read_array32 out' off = ok (.Ok v) := by
  have hv : v.val.length = 32 := by simp
  obtain ⟨out', hput, hw⟩ := hm.write_array32 out off v h
  have hl := writesAt_length (by rw [hv]; exact h) hw
  have hs := writesAt_slice (by rw [hv]; exact h) hw
  rw [hv] at hs
  have hmax : off.val + 32 ≤ Usize.max := le_trans h (Slice.length_ineq out)
  obtain ⟨x, hx, hxv⟩ := (hm.read_array32 out' off hmax).fits (by rw [hl]; exact h)
  have hxv' : x.val = id (out'.val.slice off.val (off.val + 32)) := hxv
  refine ⟨out', hput, ?_⟩
  rw [hx, show x = v from Aeneas.Std.Array.ext x v (by rw [hxv', id, hs])]

end Headline.StateBytes
