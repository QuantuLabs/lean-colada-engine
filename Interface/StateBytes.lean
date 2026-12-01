/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Aeneas.Std.Array

/-!
# Interface of the extracted byte helpers of `state/orders.rs` and `state/cross.rs`

Interface of the extracted byte helpers of `state/orders.rs` and `state/cross.rs`, programs/engine
at commit 8f7606dd: the writers `put32`, `put64`, `write_array32` and `write_u64`, the readers
`get32`, `get64`, `read_array32` and `read_u64`, the account checks `header` and `zero`, and
`CrossAllocationStatusVNext::decode`. The status type is abstract and read through its
`repr(u8)` value.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.StateBytes

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- `out'` is `out` with the bytes `w` at `off`: the bytes of `out` before `off`, then `w`, then
    the bytes of `out` after the `w.length` bytes at `off`. -/
def WritesAt (out out' : Slice Std.U8) (off : Std.Usize) (w : List Std.U8) : Prop :=
  out'.val = out.val.take off.val ++ w ++ out.val.drop (off.val + w.length)

/-- `out'` is `out` with `n` bytes at `off` whose little-endian value is `v`. -/
def WritesNum (out out' : Slice Std.U8) (off : Std.Usize) (n v : Nat) : Prop :=
  ∃ w, w.length = n ∧ leNum w = v ∧ WritesAt out out' off w

/-- The extracted functions, with the error type of the extraction and its reading as a code;
    `Status` is the cross allocation status type and `byte` its `repr(u8)` value. -/
structure Model where
  E : Type
  code : E → Nat
  Status : Type
  byte : Status → Nat
  put32 : Slice Std.U8 → Std.Usize → Array Std.U8 32#usize → Result (Slice Std.U8)
  put64 : Slice Std.U8 → Std.Usize → Std.U64 → Result (Slice Std.U8)
  write_array32 : Slice Std.U8 → Std.Usize → Array Std.U8 32#usize → Result (Slice Std.U8)
  write_u64 : Slice Std.U8 → Std.Usize → Std.U64 → Result (Slice Std.U8)
  get32 : Slice Std.U8 → Std.Usize → Result (core.result.Result (Array Std.U8 32#usize) E)
  get64 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  read_array32 : Slice Std.U8 → Std.Usize → Result (core.result.Result (Array Std.U8 32#usize) E)
  read_u64 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  header : Slice Std.U8 → Std.Usize → Array Std.U8 8#usize → Result (core.result.Result Unit E)
  zero : Slice Std.U8 → Std.Usize → Std.Usize → Result (core.result.Result Unit E)
  status_decode : Std.U8 → Result (core.result.Result Status E)

/-- The statements. A writer, with its bytes inside the output, returns the output with the value
    at the offset and every other byte unchanged. `get32` and `get64`, with their bytes inside the
    input, return those bytes or their little-endian value. `read_array32` and `read_u64`, when the
    end of their bytes fits in a `usize`, return those bytes or their little-endian value when they
    are inside the input, and `InvalidAccountData` otherwise. `header` accepts an input of the
    given length whose first 9 bytes are the magic and the version 1; `zero` accepts a range of
    zero bytes inside the input. `decode` returns the status whose value is the byte for a byte
    below 5, and `InvalidAccountData` otherwise; each status is decoded from its value. -/
structure Refines (m : Model) : Prop where
  put32 : ∀ out off v, off.val + 32 ≤ out.val.length →
    ∃ out', m.put32 out off v = ok out' ∧ WritesAt out out' off v.val
  put64 : ∀ out off v, off.val + 8 ≤ out.val.length →
    ∃ out', m.put64 out off v = ok out' ∧ WritesNum out out' off 8 v.val
  write_array32 : ∀ out off v, off.val + 32 ≤ out.val.length →
    ∃ out', m.write_array32 out off v = ok out' ∧ WritesAt out out' off v.val
  write_u64 : ∀ out off v, off.val + 8 ≤ out.val.length →
    ∃ out', m.write_u64 out off v = ok out' ∧ WritesNum out out' off 8 v.val
  get32 : ∀ input off, off.val + 32 ≤ input.val.length →
    ∃ a, m.get32 input off = ok (.Ok a) ∧ a.val = input.val.slice off.val (off.val + 32)
  get64 : ∀ input off, off.val + 8 ≤ input.val.length →
    ∃ x, m.get64 input off = ok (.Ok x) ∧ x.val = leNum (input.val.slice off.val (off.val + 8))
  read_array32 : ∀ input off, off.val + 32 ≤ Usize.max →
    ReadsAt m.code (·.val) id 32 input off (m.read_array32 input off) INVALID_ACCOUNT_DATA
  read_u64 : ∀ input off, off.val + 8 ≤ Usize.max →
    ReadsAt m.code (·.val) leNum 8 input off (m.read_u64 input off) INVALID_ACCOUNT_DATA
  header : ∀ input len magic, input.val.length = len.val →
    input.val.take 9 = magic.val ++ [1#u8] → m.header input len magic = ok (.Ok ())
  zero : ∀ input a b, a.val ≤ b.val → b.val ≤ input.val.length →
    (∀ x ∈ input.val.slice a.val b.val, x = 0#u8) → m.zero input a b = ok (.Ok ())
  status_decode : ∀ v, Interface.Refines m.code (m.status_decode v) m.byte
    (if v.val < 5 then .ok v.val else .error INVALID_ACCOUNT_DATA)
  status_byte : ∀ s v, v.val = m.byte s → m.status_decode v = ok (.Ok s)

end Interface.StateBytes
