/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Aeneas.Std.Array

/-!
# Interface of the extracted `num::bytes` functions

The extracted `num::bytes` functions `read_u128_le` (bytes.rs:2) and `write_u128_le`
(bytes.rs:7) at commit 8f7606dd: their signatures and what each one returns.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.NumBytes

/-- The extracted functions. `write_u128_le` takes the 16 bytes it overwrites and returns the new
    16 bytes. -/
structure Model where
  read_u128_le : Array Std.U8 16#usize → Result Std.U128
  write_u128_le : Array Std.U8 16#usize → Std.U128 → Result (Array Std.U8 16#usize)

/-- What each function returns, on every input: `read_u128_le` returns the little-endian value of
    the 16 bytes (`leNum`); `write_u128_le` returns 16 bytes whose little-endian value is the
    value, the same whatever the bytes it overwrites. Neither panics. -/
structure Refines (m : Model) : Prop where
  read_u128_le : ∀ b, ∃ v, m.read_u128_le b = ok v ∧ v.val = leNum b.val
  write_u128_le : ∀ b v, ∃ b', m.write_u128_le b v = ok b' ∧ leNum b'.val = v.val ∧
    ∀ b2, m.write_u128_le b2 v = ok b'

end Interface.NumBytes
