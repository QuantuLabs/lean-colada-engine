/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes

/-!
# Interface of the extracted `oracle::route::generation`

Interface of the extracted `oracle::route::generation` (programs/engine/src/oracle/route.rs:243,
engine tree d8a4d29f): the 8 generation bytes of a classic Mimir account.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RouteGeneration

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The extracted function, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  generation : Slice Std.U8 → Result (core.result.Result (Slice Std.U8) E)

/-- On every input, `generation` returns (never panics) the 8 bytes at 512 (`a2::GENERATION`)
    when they are inside the data, and `InvalidAccountData` otherwise. -/
structure Refines (m : Model) : Prop where
  generation : ∀ x : Slice Std.U8,
    ReadsAt m.code (·.val) id 8 x 512#usize (m.generation x) INVALID_ACCOUNT_DATA

end Interface.RouteGeneration
