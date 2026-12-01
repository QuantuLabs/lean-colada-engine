/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.BucketCodecM

/-!
# Interface of the owner bucket codec `OwnerBucketTraderVNext` of `state/accounts.rs`

Interface of the owner bucket `OwnerBucketTraderVNext` of `state/accounts.rs` at the program
candidate edba36ea (engine d8a4d29f): `encode_with_role` (:1027) with `encode` (:1017, role 1)
and `encode_cross` (:1022, role 2), `decode_with_role` (:1087) with `decode` (:1077, role 1) and
`decode_cross` (:1082, role 2), and the ring functions `read_u64_array` (:1268) and
`write_u64_array` (:1348). Their signatures as Aeneas gives them, and what they return, stated
against `Spec/BucketCodecM.lean`, the errors of the extraction read as the codes of
`EngineError`. The account type is abstract; `view` reads an account as numbers.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.BucketCodec
open RealSpec.BucketCodecM Spec.ByteLayoutM

/-- The extracted functions, with the error type of the extraction read through `code`, and the
    reading `view` of the account type `Account` (`OwnerBucketTraderVNext`) as numbers: each key
    as its byte values, each ring as its 50 values, every other field as its value. -/
structure Model where
  E : Type
  code : E → Nat
  Account : Type
  view : Account → Bucket
  encode_with_role : Account → Std.U8 → Result (core.result.Result (Array Std.U8 1136#usize) E)
  encode : Account → Result (core.result.Result (Array Std.U8 1136#usize) E)
  encode_cross : Account → Result (core.result.Result (Array Std.U8 1136#usize) E)
  decode_with_role : Slice Std.U8 → Std.U8 → Result (core.result.Result Account E)
  decode : Slice Std.U8 → Result (core.result.Result Account E)
  decode_cross : Slice Std.U8 → Result (core.result.Result Account E)
  read_u64_array : Slice Std.U8 → Std.Usize →
    Result (core.result.Result (Array Std.U64 50#usize) E)
  write_u64_array : Slice Std.U8 → Std.Usize → Array Std.U64 50#usize →
    Result ((core.result.Result Unit E) × Slice Std.U8)

/-- The statements. `view` reads every account as values an `OwnerBucketTraderVNext` can hold,
    and two accounts read the same only when they are equal. On every account, role and input
    slice, each codec function returns (no panic, no failed arithmetic check) and its answer reads
    as the specification: the bytes `encode_with_role` returns as their values, the input of
    `decode_with_role` as its byte values, the role as its value; `encode` and `decode` are the
    role 1, `encode_cross` and `decode_cross` the role 2. On every slice and offset where the 400
    bytes of a ring fit, `read_u64_array` returns the 50 values of the 8-byte little-endian groups
    there, and `write_u64_array` returns the slice with those 400 bytes replaced by the bytes of
    the ring, every other byte unchanged. Where they do not fit, `read_u64_array` refuses with
    `InvalidAccountData`, and `write_u64_array` refuses with `InvalidAccountData` and returns the
    slice with the bytes of its `(length - offset) / 8` first cells written at the offset, every
    other byte unchanged. The specification functions are named in full: inside `Refines` the
    earlier fields `encode` and `decode` hide them. -/
structure Refines (m : Model) : Prop where
  view_shaped : ∀ a, Shaped (m.view a)
  view_inj : ∀ a b, m.view a = m.view b → a = b
  encode_with_role : ∀ a (role : Std.U8),
    Interface.Refines m.code (m.encode_with_role a role) (fun out => out.val.map (·.val))
      (RealSpec.BucketCodecM.encode role.val (m.view a))
  encode : ∀ a,
    Interface.Refines m.code (m.encode a) (fun out => out.val.map (·.val))
      (RealSpec.BucketCodecM.encode 1 (m.view a))
  encode_cross : ∀ a,
    Interface.Refines m.code (m.encode_cross a) (fun out => out.val.map (·.val))
      (RealSpec.BucketCodecM.encode 2 (m.view a))
  decode_with_role : ∀ (input : Slice Std.U8) (role : Std.U8),
    Interface.Refines m.code (m.decode_with_role input role) m.view
      (RealSpec.BucketCodecM.decode role.val (input.val.map (·.val)))
  decode : ∀ input : Slice Std.U8,
    Interface.Refines m.code (m.decode input) m.view
      (RealSpec.BucketCodecM.decode 1 (input.val.map (·.val)))
  decode_cross : ∀ input : Slice Std.U8,
    Interface.Refines m.code (m.decode_cross input) m.view
      (RealSpec.BucketCodecM.decode 2 (input.val.map (·.val)))
  read_u64_array : ∀ (input : Slice Std.U8) (off : Std.Usize),
    off.val + 400 ≤ input.val.length →
    ∃ a, m.read_u64_array input off = ok (.Ok a) ∧
      a.val.map (·.val) = chunks 50 (bytes (input.val.map (·.val)) off.val (off.val + 400))
  write_u64_array : ∀ (out : Slice Std.U8) (off : Std.Usize) (vs : Array Std.U64 50#usize),
    off.val + 400 ≤ out.val.length →
    ∃ out', m.write_u64_array out off vs = ok (.Ok (), out') ∧
      out'.val.map (·.val) =
        write (out.val.map (·.val)) off.val (RealSpec.BucketCodecM.ring (vs.val.map (·.val)))
  read_u64_array_out : ∀ (input : Slice Std.U8) (off : Std.Usize),
    input.val.length < off.val + 400 →
    ∃ e, m.read_u64_array input off = ok (.Err e) ∧ m.code e = IAD
  write_u64_array_out : ∀ (out : Slice Std.U8) (off : Std.Usize) (vs : Array Std.U64 50#usize),
    out.val.length < off.val + 400 →
    ∃ e out', m.write_u64_array out off vs = ok (.Err e, out') ∧ m.code e = IAD ∧
      out'.val.map (·.val) = write (out.val.map (·.val)) off.val
        (RealSpec.BucketCodecM.ring ((vs.val.map (·.val)).take ((out.val.length - off.val) / 8)))

end Interface.BucketCodec
