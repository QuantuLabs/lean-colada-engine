/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.CrossAllocationCodec
public import Aeneas.Std.Array
public import Aeneas.Std.Slice

/-!
# Interface of the extracted codec of the cross allocation record, `state/cross.rs`

Interface of the extracted codec of the cross allocation record, `state/cross.rs`
(programs/engine at the program candidate d8a4d29f): `CrossAllocationVNext::encode`
(cross.rs:129) and `CrossAllocationVNext::decode` (cross.rs:178). The record type is abstract
and read through `view` as a `Spec.CrossAllocationCodec.Record`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CrossAllocationCodec

/-- The extracted functions, with the error type of the extraction and its reading as a code; `R`
    is the record type and `view` its reading. -/
structure Model where
  E : Type
  code : E → Nat
  R : Type
  view : R → Spec.CrossAllocationCodec.Record
  encode : R → Result (core.result.Result (Array Std.U8 320#usize) E)
  decode : Slice Std.U8 → Result (core.result.Result R E)

/-- The statements. `encode` returns (never panics) the answer of `Spec.CrossAllocationCodec.encode`
    on the record read, its bytes as byte values; `decode` returns (never panics) the answer of
    `Spec.CrossAllocationCodec.decode` on the byte values of its input. Two records read the same
    are the same record, and every record read fits the Rust types of the fields. -/
structure Refines (m : Model) : Prop where
  encode : ∀ x, Interface.Refines m.code (m.encode x) (fun a => a.val.map (·.val))
    (Spec.CrossAllocationCodec.encode (m.view x))
  decode : ∀ b, Interface.Refines m.code (m.decode b) m.view
    (Spec.CrossAllocationCodec.decode (b.val.map (·.val)))
  view_inj : ∀ x y, m.view x = m.view y → x = y
  view_fits : ∀ x, Spec.CrossAllocationCodec.Fits (m.view x)

end Interface.CrossAllocationCodec
