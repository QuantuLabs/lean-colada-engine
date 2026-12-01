/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes
public import Aeneas.Std.Scalar

/-!
# Byte values of `u8` lists, for the Interface and Headline files of the account codecs

Byte values of `u8` lists, for the Interface and Headline files of the account codecs: the value
of each byte is below 256, and a list of bytes is determined by its values.
-/

@[expose] public section
open Aeneas Aeneas.Std

namespace Interface.CodecVals

theorem u8_lt (b : Std.U8) : b.val < 256 := by
  have h := b.hBounds
  simpa [UScalarTy.numBits] using h

/-- The values of a list of bytes are bytes. -/
theorem vals_bytes (l : List Std.U8) : Spec.CodecBytes.Bytes (l.map (·.val)) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨b, -, rfl⟩ := hx
  exact u8_lt b

/-- Two lists of bytes with the same values are the same list. -/
theorem vals_inj {l m : List Std.U8} (h : l.map (·.val) = m.map (·.val)) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons x xs ih =>
    cases m with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [ih h.2, (UScalar.eq_equiv x y).mpr h.1]

end Interface.CodecVals
