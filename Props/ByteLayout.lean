/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Array
public import Aeneas.Std.Slice

/-!
# Bytes laid out piece by piece, for the layout statements of the account codecs

Bytes laid out piece by piece, for the layout statements of the account codecs: two byte strings
that agree on a piece agree at each index of it; two pieces of zero bytes over the same range are
equal. Pure Lean on the lists of the Aeneas library.

Proven on the specification only; `Headline.PositionCodec` and `Headline.SolvencyCodec` state them
on the extracted functions.
-/

@[expose] public section
open Aeneas Aeneas.Std

namespace Props.ByteLayout

/-- Two lists that agree on the piece `k ..< e` agree at each index of it. -/
theorem get_of_slice {α : Type} {b b' : List α} {k e i : Nat} (hb : e ≤ b.length)
    (hb' : e ≤ b'.length) (h : b.slice k e = b'.slice k e) (hi1 : k ≤ i) (hi2 : i < e) :
    b[i]? = b'[i]? := by
  have h2 : (b.slice k e)[i - k]? = (b'.slice k e)[i - k]? := by rw [h]
  rw [List.getElem?_slice k e (i - k) b ⟨hb, by omega⟩,
    List.getElem?_slice k e (i - k) b' ⟨hb', by omega⟩,
    show k + (i - k) = i by omega] at h2
  exact h2

/-- Two pieces of zero bytes over the same range inside both lists are equal. -/
theorem slice_eq_of_zeros {b b' : List Std.U8} {i j : Nat} (hb : j ≤ b.length)
    (hb' : j ≤ b'.length) (h : ∀ x ∈ b.slice i j, x = 0#u8) (h' : ∀ x ∈ b'.slice i j, x = 0#u8) :
    b.slice i j = b'.slice i j := by
  have l1 : (b.slice i j).length = j - i := by rw [List.slice_length]; omega
  have l2 : (b'.slice i j).length = j - i := by rw [List.slice_length]; omega
  rw [List.eq_replicate_iff.2 ⟨l1, h⟩, List.eq_replicate_iff.2 ⟨l2, h'⟩]

theorem len_a32 (a : Array Std.U8 32#usize) : a.val.length = 32 := by
  have h := a.property
  simpa using h

theorem len_u64 (x : Std.U64) : (core.num.U64.to_le_bytes x).val.length = 8 := by
  have h := (core.num.U64.to_le_bytes x).property
  simpa using h

theorem len_i64 (x : Std.I64) : (core.num.I64.to_le_bytes x).val.length = 8 := by
  have h := (core.num.I64.to_le_bytes x).property
  simpa using h

theorem len_u128 (x : Std.U128) : (core.num.U128.to_le_bytes x).val.length = 16 := by
  have h := (core.num.U128.to_le_bytes x).property
  simpa using h

theorem len_i128 (x : Std.I128) : (core.num.I128.to_le_bytes x).val.length = 16 := by
  have h := (core.num.I128.to_le_bytes x).property
  simpa using h

theorem len_u32 (x : Std.U32) : (core.num.U32.to_le_bytes x).val.length = 4 := by
  have h := (core.num.U32.to_le_bytes x).property
  simpa using h

theorem len_u16 (x : Std.U16) : (core.num.U16.to_le_bytes x).val.length = 2 := by
  have h := (core.num.U16.to_le_bytes x).property
  simpa using h

theorem len_i16 (x : Std.I16) : (core.num.I16.to_le_bytes x).val.length = 2 := by
  have h := (core.num.I16.to_le_bytes x).property
  simpa using h

end Props.ByteLayout
