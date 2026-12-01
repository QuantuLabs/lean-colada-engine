/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.RingRows
public import Spec.ModuleRow
/-!
# Interface of the module row `layout_module` of `oracle/evidence.rs`

`layout_module` (`programs/engine/src/oracle/evidence.rs:358`, program commit 5b65de6c, engine
tree 35112c97) with the signature Aeneas gives it, and `Refines` on every input: it panics as
`moduleRowAt` of `Spec/ModuleRow.lean` says (through `Interface.RingRows.RefinesX`: an index
outside an array as `arrayOutOfBounds`, an integer overflow as `integerOverflow`, a slice range
outside the slice as `panic`), and otherwise returns its answer, the cursor after the row or the
error's code. The geometry is the extraction's type `G`, read through `rows`, the start of each
of its rows; the account is read as the list of its byte values. This file states the property;
it does not prove it and does not establish what the caller passes.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ModuleRow
open RealSpec.ModuleRow
open Interface.OracleEvidence (bytes)

/-- The answer of `layout_module`: `Ok` with the cursor after the row, or the error's code. -/
def modR {E : Type} (code : E → Nat) (res : core.result.Result Unit E × Std.Usize) :
    Except Nat Nat :=
  match res.1 with
  | .Ok _ => .ok res.2.val
  | .Err e => .error (code e)

/-- `layout_module` as Aeneas extracts it, with the extraction's error type and its code, the
    geometry type `G` and the start of each row of a geometry. -/
structure Model where
  E : Type
  code : E → Nat
  G : Type
  rows : G → List Nat
  layout_module : Slice Std.U8 → G → Std.Usize → Std.Usize →
    Result ((core.result.Result Unit E) × Std.Usize)

/-- On every input, `layout_module` refines `moduleRowAt`. -/
structure Refines (m : Model) : Prop where
  layout_module : ∀ x g r cursor,
    Interface.RingRows.RefinesX (m.layout_module x g r cursor) (modR m.code)
      (moduleRowAt Usize.max (bytes x) (m.rows g) r.val cursor.val)

end Interface.ModuleRow
