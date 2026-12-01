/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Aeneas.Std.Scalar

/-!
# Bytes read as numbers, for the interfaces of colada-shared

Bytes read as numbers, for the Interface files of colada-shared.
-/

@[expose] public section
open Aeneas Aeneas.Std

namespace Shared.Interface

/-- The byte values of a list of bytes. -/
def vals (l : List Std.U8) : List Nat := l.map (·.val)

theorem vals_length (l : List Std.U8) : (vals l).length = l.length := by
  simp [vals]

/-- Two lists of bytes with the same byte values are equal. -/
theorem vals_inj {l l' : List Std.U8} (h : vals l = vals l') : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => simp [vals] at h
  | cons x xs ih =>
    cases l' with
    | nil => simp [vals] at h
    | cons y ys =>
      simp only [vals, List.map_cons, List.cons.injEq] at h
      rw [UScalar.eq_of_val_eq h.1, ih h.2]

end Shared.Interface
