/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Aeneas.Std.Array

/-!
# Interface of the extracted readers of `state/episode.rs`

Interface of the extracted readers of `state/episode.rs`, programs/engine at the program
candidate 006d4f53 (`006d4f53` of the Colada program repository): the little-endian `read_u64`
(episode.rs:136) and `read_i64` (episode.rs:147).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.EpisodeRead

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  read_u64 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  read_i64 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.I64 E)

/-- When `offset + 8` is at most `usize::MAX`, each reader returns (never panics) the
    little-endian value of the 8 bytes at the offset when they are inside the input (for
    `read_i64`, the value of its 64 bits), and `InvalidAccountData` otherwise. -/
structure Refines (m : Model) : Prop where
  read_u64 : ∀ input off, off.val + 8 ≤ Usize.max →
    ReadsAt m.code (·.val) leNum 8 input off (m.read_u64 input off) INVALID_ACCOUNT_DATA
  read_i64 : ∀ input off, off.val + 8 ≤ Usize.max →
    ReadsAt m.code (·.bv.toNat) leNum 8 input off (m.read_i64 input off) INVALID_ACCOUNT_DATA

end Interface.EpisodeRead
