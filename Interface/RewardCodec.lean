/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.RewardCodec
public import Aeneas.Std.Array
public import Aeneas.Std.Slice

/-!
# Interface of the extracted codec of the close reward record, `state/reward.rs`

Interface of the extracted codec of the close reward record, `state/reward.rs` (programs/engine at
the program candidate d8a4d29f): `CloseRewardVNext::encode` (reward.rs:30) and
`CloseRewardVNext::decode` (reward.rs:56). The record type is abstract and read through `view` as
a `Spec.RewardCodec.Record`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RewardCodec

/-- The extracted functions, with the error type of the extraction and its reading as a code; `R`
    is the record type and `view` its reading. -/
structure Model where
  E : Type
  code : E → Nat
  R : Type
  view : R → Spec.RewardCodec.Record
  encode : R → Result (core.result.Result (Array Std.U8 192#usize) E)
  decode : Slice Std.U8 → Result (core.result.Result R E)

/-- The statements. `encode` returns (never panics) the answer of `Spec.RewardCodec.encode` on the
    record read, its bytes as byte values; `decode` returns (never panics) the answer of
    `Spec.RewardCodec.decode` on the byte values of its input. Two records read the same are the
    same record, and every record read fits the Rust types of the fields. -/
structure Refines (m : Model) : Prop where
  encode : ∀ x, Interface.Refines m.code (m.encode x) (fun a => a.val.map (·.val))
    (Spec.RewardCodec.encode (m.view x))
  decode : ∀ b, Interface.Refines m.code (m.decode b) m.view
    (Spec.RewardCodec.decode (b.val.map (·.val)))
  view_inj : ∀ x y, m.view x = m.view y → x = y
  view_fits : ∀ x, Spec.RewardCodec.Fits (m.view x)

end Interface.RewardCodec
