/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.RingRows
public import Spec.LayoutRow
/-!
# Interface of the membership row `layout_row` of `oracle/evidence.rs`

`layout_row` (`programs/engine/src/oracle/evidence.rs:332`, program commit 5b65de6c, engine tree
35112c97) with the signature Aeneas gives it, and `Refines` on every input: it panics as
`layoutRowAt` of `Spec/LayoutRow.lean` says (through `Interface.RingRows.RefinesX`: an index
outside an array as `arrayOutOfBounds`, an integer overflow as `integerOverflow`), and otherwise
returns its answer: on `Ok` the geometry and the cursor after the row, or the error's code. The
geometry is the extraction's type `G`, read as numbers through `geom` (`Geom` of
`Spec/OracleEvidence.lean`); the account is read as the list of its byte values. On a refusal the
geometry and the cursor handed back are not stated. This file states the property; it does not
prove it and does not establish what the caller passes.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.LayoutRow
open RealSpec.LayoutRow
open RealSpec.OracleEvidence (Geom)
open Interface.OracleEvidence (bytes)

/-- The answer of `layout_row`: `Ok` with the geometry read by `geom` and the cursor after the
    row, or the error's code. -/
def rowR {E G : Type} (code : E → Nat) (geom : G → Geom)
    (res : core.result.Result Unit E × G × Std.Usize) : Except Nat (Geom × Nat) :=
  match res.1 with
  | .Ok _ => .ok (geom res.2.1, res.2.2.val)
  | .Err e => .error (code e)

/-- `layout_row` as Aeneas extracts it, with the extraction's error type and its code, the
    geometry type `G` and its reading as numbers. -/
structure Model where
  E : Type
  code : E → Nat
  G : Type
  geom : G → Geom
  layout_row : Slice Std.U8 → G → Std.Usize → Std.Usize → Std.Usize →
    Result ((core.result.Result Unit E) × G × Std.Usize)

/-- On every input, `layout_row` refines `layoutRowAt`. -/
structure Refines (m : Model) : Prop where
  layout_row : ∀ x g n r cursor,
    Interface.RingRows.RefinesX (m.layout_row x g n r cursor) (rowR m.code m.geom)
      (layoutRowAt Usize.max (bytes x) (m.geom g) n.val r.val cursor.val)

end Interface.LayoutRow
