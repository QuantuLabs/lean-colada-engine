/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.LivenessTotal
/-!
# Witnesses for `Interface/LivenessTotal.lean`

`sixteen` is a slice of sixteen bytes: `1`, `2`, then fourteen zeros. The premises of
`Total.u16_at_inside`, `Total.u64_at_inside`, `Total.i64_at_inside`, `Total.u128_at_inside` and
`Total.zero_inside` hold on it. For every model that meets `Total`: the readers at offset 0 return
the little-endian value 513 (`1 + 256 * 2`) and not 0; `zero` is true on the fourteen zero bytes
and false on the whole slice; a read past the end of the slice, an inverted range and a range end
past `usize::MAX` fail with the failure `Total` names.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.LivenessTotal
open Interface.Liveness

/-- A `usize` holds `2 ^ 32 - 1`. -/
theorem u32_max_le_usize_max : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max_eq, U64.max_eq] <;> omega

/-- Sixteen bytes: `1`, `2`, then fourteen zeros. -/
def sixteen : Slice Std.U8 :=
  Slice.from ([1#u8, 2#u8] ++ List.replicate 14 0#u8)
    (Nat.le_trans (by decide) u32_max_le_usize_max)

/-- The bytes of `sixteen`. -/
theorem sixteen_val : sixteen.val = [1#u8, 2#u8] ++ List.replicate 14 0#u8 := by
  unfold sixteen
  exact Slice.from_val _ _

/-- `sixteen` has sixteen bytes. -/
theorem sixteen_length : sixteen.val.length = 16 := by
  rw [sixteen_val]
  rfl

/-- Witness for the premise of `Total.u16_at_inside`: offset 0 of `sixteen`. -/
theorem u16_at_inside_witness : (0#usize : Std.Usize).val + 2 ≤ sixteen.val.length := by
  rw [sixteen_length]
  simp

/-- Witness for the premises of `Total.u64_at_inside` and `Total.i64_at_inside`: offset 0 of
    `sixteen`. -/
theorem u64_at_inside_witness : (0#usize : Std.Usize).val + 8 ≤ sixteen.val.length := by
  rw [sixteen_length]
  simp

/-- Witness for the premise of `Total.u128_at_inside`: offset 0 of `sixteen`. -/
theorem u128_at_inside_witness : (0#usize : Std.Usize).val + 16 ≤ sixteen.val.length := by
  rw [sixteen_length]
  simp

/-- Witness for the premises of `Total.zero_inside`: the range `2..16` of `sixteen`. -/
theorem zero_inside_witness :
    (2#usize : Std.Usize).val ≤ (16#usize : Std.Usize).val ∧
      (16#usize : Std.Usize).val ≤ sixteen.val.length := by
  rw [sixteen_length]
  simp

variable {m : Model}

/-- `u16_at` at offset 0 of `sixteen` returns `1 + 256 * 2`. -/
theorem Total.u16_at_sixteen (h : Total m) :
    ∃ x, m.u16_at sixteen 0#usize = ok x ∧ x.val = 513 := by
  obtain ⟨x, hx, hv⟩ := h.u16_at_inside sixteen 0#usize u16_at_inside_witness
  refine ⟨x, hx, ?_⟩
  rw [hv, sixteen_val, show (0#usize : Std.Usize).val = 0 by simp]
  decide

/-- Negative control: `u16_at` at offset 0 of `sixteen` does not return 0. -/
theorem Total.u16_at_sixteen_ne (h : Total m) : m.u16_at sixteen 0#usize ≠ ok 0#u16 := by
  obtain ⟨x, hx, hv⟩ := h.u16_at_sixteen
  rw [hx]
  intro he
  simp only [ok.injEq] at he
  rw [he] at hv
  simp at hv

/-- `u16_at` at offset 15 of `sixteen` reads past the end: `arrayOutOfBounds`. -/
theorem Total.u16_at_sixteen_out (h : Total m) :
    m.u16_at sixteen 15#usize = fail .arrayOutOfBounds := by
  have hu := h.u16_at sixteen 15#usize
  have h15 : (15#usize : Std.Usize).val = 15 := by simp
  rw [ite_eq_right (show ¬ (15#usize : Std.Usize).val + 2 ≤ sixteen.val.length by
    rw [h15, sixteen_length]; omega)] at hu
  exact hu

/-- `u64_at` at offset 0 of `sixteen` returns the little-endian value 513. -/
theorem Total.u64_at_sixteen (h : Total m) :
    ∃ x, m.u64_at sixteen 0#usize = ok x ∧ x.val = 513 := by
  obtain ⟨x, hx, hv⟩ := h.u64_at_inside sixteen 0#usize u64_at_inside_witness
  refine ⟨x, hx, ?_⟩
  rw [hv, sixteen_val, show (0#usize : Std.Usize).val = 0 by simp]
  decide

/-- Negative control: `u64_at` at offset 0 of `sixteen` does not return 0. -/
theorem Total.u64_at_sixteen_ne (h : Total m) : m.u64_at sixteen 0#usize ≠ ok 0#u64 := by
  obtain ⟨x, hx, hv⟩ := h.u64_at_sixteen
  rw [hx]
  intro he
  simp only [ok.injEq] at he
  rw [he] at hv
  simp at hv

/-- `u64_at` at offset 9 of `sixteen` reads past the end: `panic`. -/
theorem Total.u64_at_sixteen_out (h : Total m) : m.u64_at sixteen 9#usize = fail .panic := by
  have hu := h.u64_at sixteen 9#usize
  have h9 : (9#usize : Std.Usize).val = 9 := by simp
  have hm := u32_max_le_usize_max
  rw [ite_eq_right (show ¬ Usize.max < (9#usize : Std.Usize).val + 8 by omega),
    ite_eq_left (show sixteen.val.length < (9#usize : Std.Usize).val + 8 by
      rw [h9, sixteen_length]; omega)] at hu
  exact hu

/-- `u64_at` at offset `usize::MAX`: the end of the range passes `usize::MAX`,
    `integerOverflow`. -/
theorem Total.u64_at_sixteen_overflow (h : Total m) :
    m.u64_at sixteen core.num.Usize.MAX = fail .integerOverflow := by
  have hu := h.u64_at sixteen core.num.Usize.MAX
  have hv : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  rw [ite_eq_left (show Usize.max < core.num.Usize.MAX.val + 8 by omega)] at hu
  exact hu

/-- `i64_at` at offset 0 of `sixteen` returns the bit pattern 513. -/
theorem Total.i64_at_sixteen (h : Total m) :
    ∃ x, m.i64_at sixteen 0#usize = ok x ∧ x.bv.toNat = 513 := by
  obtain ⟨x, hx, hv⟩ := h.i64_at_inside sixteen 0#usize u64_at_inside_witness
  refine ⟨x, hx, ?_⟩
  rw [hv, sixteen_val, show (0#usize : Std.Usize).val = 0 by simp]
  decide

/-- `i64_at` at offset 9 of `sixteen` reads past the end: `panic`. -/
theorem Total.i64_at_sixteen_out (h : Total m) : m.i64_at sixteen 9#usize = fail .panic := by
  have hu := h.i64_at sixteen 9#usize
  have h9 : (9#usize : Std.Usize).val = 9 := by simp
  have hm := u32_max_le_usize_max
  rw [ite_eq_right (show ¬ Usize.max < (9#usize : Std.Usize).val + 8 by omega),
    ite_eq_left (show sixteen.val.length < (9#usize : Std.Usize).val + 8 by
      rw [h9, sixteen_length]; omega)] at hu
  exact hu

/-- `u128_at` at offset 0 of `sixteen` returns the little-endian value 513. -/
theorem Total.u128_at_sixteen (h : Total m) :
    ∃ x, m.u128_at sixteen 0#usize = ok x ∧ x.val = 513 := by
  obtain ⟨x, hx, hv⟩ := h.u128_at_inside sixteen 0#usize u128_at_inside_witness
  refine ⟨x, hx, ?_⟩
  rw [hv, sixteen_val, show (0#usize : Std.Usize).val = 0 by simp]
  decide

/-- `u128_at` at offset 1 of `sixteen` reads past the end: `panic`. -/
theorem Total.u128_at_sixteen_out (h : Total m) : m.u128_at sixteen 1#usize = fail .panic := by
  have hu := h.u128_at sixteen 1#usize
  have h1 : (1#usize : Std.Usize).val = 1 := by simp
  have hm := u32_max_le_usize_max
  rw [ite_eq_right (show ¬ Usize.max < (1#usize : Std.Usize).val + 16 by omega),
    ite_eq_left (show sixteen.val.length < (1#usize : Std.Usize).val + 16 by
      rw [h1, sixteen_length]; omega)] at hu
  exact hu

/-- `zero` on the bytes `2..16` of `sixteen`, all zero, returns true. -/
theorem Total.zero_sixteen (h : Total m) : m.zero sixteen 2#usize 16#usize = ok true := by
  rw [h.zero_inside sixteen 2#usize 16#usize zero_inside_witness.1 zero_inside_witness.2,
    sixteen_val, show (2#usize : Std.Usize).val = 2 by simp,
    show (16#usize : Std.Usize).val = 16 by simp]
  exact congrArg ok (by decide)

/-- Negative control: `zero` on the whole of `sixteen`, whose first byte is 1, returns false. -/
theorem Total.zero_sixteen_whole (h : Total m) : m.zero sixteen 0#usize 16#usize = ok false := by
  have h0 : (0#usize : Std.Usize).val = 0 := by simp
  have h16 : (16#usize : Std.Usize).val = 16 := by simp
  have hl := sixteen_length
  rw [h.zero_inside sixteen 0#usize 16#usize (by omega) (by omega),
    sixteen_val, h0, h16]
  exact congrArg ok (by decide)

/-- `zero` on the inverted range `3..2` fails: `panic`. -/
theorem Total.zero_sixteen_inverted (h : Total m) :
    m.zero sixteen 3#usize 2#usize = fail .panic := by
  have hz := h.zero sixteen 3#usize 2#usize
  have h3 : (3#usize : Std.Usize).val = 3 := by simp
  have h2 : (2#usize : Std.Usize).val = 2 := by simp
  rw [ite_eq_right (show ¬ ((3#usize : Std.Usize).val ≤ (2#usize : Std.Usize).val ∧
    (2#usize : Std.Usize).val ≤ sixteen.val.length) by rw [h3, h2]; omega)] at hz
  exact hz

/-- `zero` on the range `0..17`, past the end of `sixteen`, fails: `panic`. -/
theorem Total.zero_sixteen_out (h : Total m) :
    m.zero sixteen 0#usize 17#usize = fail .panic := by
  have hz := h.zero sixteen 0#usize 17#usize
  have h0 : (0#usize : Std.Usize).val = 0 := by simp
  have h17 : (17#usize : Std.Usize).val = 17 := by simp
  rw [ite_eq_right (show ¬ ((0#usize : Std.Usize).val ≤ (17#usize : Std.Usize).val ∧
    (17#usize : Std.Usize).val ≤ sixteen.val.length) by
      rw [h0, h17, sixteen_length]; omega)] at hz
  exact hz

end Interface.LivenessTotal
