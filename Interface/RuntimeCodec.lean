/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.RuntimeCodec
public import Aeneas.Std.Array

/-!
# Interface of the extracted codec of the runtime record, `state/matcher.rs`

Interface of the extracted codec of the runtime record, `state/matcher.rs`
(programs/engine at the program candidate d8a4d29f): `MatcherRuntimeVNext::encode` (matcher.rs:458), which writes
into a `[u8; 512]` given by `&mut` (extracted as a function from the old array to the new one),
and `MatcherRuntimeVNext::decode` (matcher.rs:376). The record type is abstract and read through
`view` as a `Spec.RuntimeCodec.Record`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RuntimeCodec

/-- The extracted functions, with the error type of the extraction and its reading as a code; `R`
    is the record type and `view` its reading. -/
structure Model where
  E : Type
  code : E → Nat
  R : Type
  view : R → Spec.RuntimeCodec.Record
  encode : R → Array Std.U8 512#usize → Result (Array Std.U8 512#usize)
  decode : Slice Std.U8 → Result (core.result.Result R E)

/-- The statements. `encode` returns (never panics), whatever the array it writes into, the 512
    bytes `Spec.RuntimeCodec.bytes` of the record read; `decode` returns (never panics) the answer
    of `Spec.RuntimeCodec.decode` on the byte values of its input. Two records read the same are
    the same record, and every record read fits the Rust types of the fields. -/
structure Refines (m : Model) : Prop where
  encode : ∀ x out, ∃ a, m.encode x out = ok a ∧
    a.val.map (·.val) = Spec.RuntimeCodec.bytes (m.view x)
  decode : ∀ b, Interface.Refines m.code (m.decode b) m.view
    (Spec.RuntimeCodec.decode (b.val.map (·.val)))
  view_inj : ∀ x y, m.view x = m.view y → x = y
  view_fits : ∀ x, Spec.RuntimeCodec.Fits (m.view x)

end Interface.RuntimeCodec
