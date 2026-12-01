/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Aeneas.Std.Array

/-!
# Interface of the extracted account readers of `state/accounts.rs`

Interface of the extracted account readers of `state/accounts.rs`, programs/engine at commit
8f7606dd: `read_bytes`, `read_array32` and the little-endian `read_u16`, `read_u32`,
`read_u64`, `read_u128`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.AccountsRead

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  read_bytes : (N : Std.Usize) → Slice Std.U8 → Std.Usize →
    Result (core.result.Result (Array Std.U8 N) E)
  read_array32 : Slice Std.U8 → Std.Usize → Result (core.result.Result (Array Std.U8 32#usize) E)
  read_u16 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U16 E)
  read_u32 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U32 E)
  read_u64 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  read_u128 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U128 E)

/-- On every input, each reader returns (never panics) the bytes at the offset, or their
    little-endian value, when they are inside the input, and `InvalidAccountData` otherwise. -/
structure Refines (m : Model) : Prop where
  read_bytes : ∀ (N : Std.Usize) input off,
    ReadsAt m.code (·.val) id N.val input off (m.read_bytes N input off) INVALID_ACCOUNT_DATA
  read_array32 : ∀ input off,
    ReadsAt m.code (·.val) id 32 input off (m.read_array32 input off) INVALID_ACCOUNT_DATA
  read_u16 : ∀ input off,
    ReadsAt m.code (·.val) leNum 2 input off (m.read_u16 input off) INVALID_ACCOUNT_DATA
  read_u32 : ∀ input off,
    ReadsAt m.code (·.val) leNum 4 input off (m.read_u32 input off) INVALID_ACCOUNT_DATA
  read_u64 : ∀ input off,
    ReadsAt m.code (·.val) leNum 8 input off (m.read_u64 input off) INVALID_ACCOUNT_DATA
  read_u128 : ∀ input off,
    ReadsAt m.code (·.val) leNum 16 input off (m.read_u128 input off) INVALID_ACCOUNT_DATA

end Interface.AccountsRead
