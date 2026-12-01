/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.NumBytes

/-!
# Headline theorems on the extracted `num::bytes` functions

Headline theorems on the extracted `num::bytes` functions, from `Interface.NumBytes`: writing a
value then reading it back gives the value, and reading 16 bytes then writing the value read
gives back the same 16 bytes.

The theorems take the `Refines` statements of `Interface.NumBytes` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.NumBytes
open Interface.NumBytes

variable {m : Model}

/-- Two lists of bytes of the same length with the same little-endian value are equal. -/
theorem leNum_inj : ∀ (l1 l2 : List Std.U8), l1.length = l2.length →
    Interface.leNum l1 = Interface.leNum l2 → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | a :: as, b :: bs, hl, hv => by
    have ha : a.val < 256 := by have h := a.hBounds; simpa [UScalarTy.numBits] using h
    have hb : b.val < 256 := by have h := b.hBounds; simpa [UScalarTy.numBits] using h
    have hv' : a.val + 256 * Interface.leNum as = b.val + 256 * Interface.leNum bs := hv
    have h0 : a.val = b.val := by omega
    have h1 : Interface.leNum as = Interface.leNum bs := by omega
    rw [UScalar.eq_of_val_eq h0, leNum_inj as bs (by simpa using hl) h1]

/-- Writing a value then reading the 16 bytes back returns the value. -/
theorem read_write (h : Refines m) (b : Array Std.U8 16#usize) (v : Std.U128)
    {b' : Array Std.U8 16#usize} (hw : m.write_u128_le b v = ok b') :
    m.read_u128_le b' = ok v := by
  obtain ⟨b1, hw1, hv1, -⟩ := h.write_u128_le b v
  have e : b1 = b' := Result.ok_injective (hw1.symm.trans hw)
  have hv1' : Interface.leNum b'.val = v.val := e ▸ hv1
  obtain ⟨v2, hr, hv2⟩ := h.read_u128_le b'
  rw [hr, UScalar.eq_of_val_eq (hv2.trans hv1')]

/-- Reading 16 bytes then writing the value read returns the same 16 bytes, over any bytes. -/
theorem write_read (h : Refines m) (b b2 : Array Std.U8 16#usize) {v : Std.U128}
    (hr : m.read_u128_le b = ok v) : m.write_u128_le b2 v = ok b := by
  obtain ⟨v1, hr1, hv1⟩ := h.read_u128_le b
  have e : v1 = v := Result.ok_injective (hr1.symm.trans hr)
  have hv1' : v.val = Interface.leNum b.val := e ▸ hv1
  obtain ⟨b', hw, hb', -⟩ := h.write_u128_le b2 v
  have hl : b'.val.length = b.val.length := by rw [b'.property, b.property]
  rw [hw, Aeneas.Std.Array.ext _ _ (leNum_inj _ _ hl (hb'.trans hv1'))]

end Headline.NumBytes
