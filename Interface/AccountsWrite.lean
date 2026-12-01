/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Props.AccountsWrite
public import Aeneas.Std.Array

/-!
# Interface of the extracted byte writers of `state/accounts.rs`

Interface of the extracted byte writers, readers and checks of `state/accounts.rs` that
`Interface/AccountsRead.lean` and `Interface/AccountsBytes.lean` do not state, programs/engine
at the program candidate d8a4d29f: the writers `write_bytes`, `write_u8`, `write_u16`,
`write_i16`, `write_u32`, `write_u64`, `write_i64`, `write_u128`, `write_i128`, `write_array32`
and `write_u192`, the encoders `encode_header` and `encode_prefix`, the readers `read_i16`,
`read_i64`, `read_i128` and `read_u192`, the checks `require_zero` and `decode_header`, and
`U192VNext::is_zero`. `U192VNext` is abstract and read through its three limbs.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.AccountsWrite
open RealSpec.AccountsWrite (INVALID_DATA leBytes twos signed putAll limbPieces headerPieces
  prefixPieces requireZero decodeHeader)

/-- The values of a list of bytes. -/
def vals (l : List Std.U8) : List Nat := l.map (·.val)

/-- A writer `x` of the pieces `ps` (offset, bytes) into `out`: it returns (never panics) the
    output that `putAll` gives on the bytes of `out` (the pieces written in order, up to the first
    one that does not fit inside `out`), with `Ok` when every piece fits and `InvalidAccountData`
    otherwise. -/
def Writes {E : Type} (code : E → Nat) (out : Slice Std.U8) (ps : List (Nat × List Nat))
    (x : Result (core.result.Result Unit E × Slice Std.U8)) : Prop :=
  ∃ r out', x = ok (r, out') ∧ vals out'.val = (putAll ps (vals out.val)).2 ∧
    readR code (fun _ => ()) r =
      (if (putAll ps (vals out.val)).1 = true then .ok () else .error INVALID_DATA)

/-- The extracted functions, with the error type of the extraction and its reading as a code;
    `U192` is the type `U192VNext` and `limbs` its three limbs, least significant first. A writer
    takes the output and returns its answer with the output after the call. -/
structure Model where
  E : Type
  code : E → Nat
  U192 : Type
  limbs : U192 → List Nat
  write_bytes : Slice Std.U8 → Std.Usize → Slice Std.U8 →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_u8 : Slice Std.U8 → Std.Usize → Std.U8 → Result (core.result.Result Unit E × Slice Std.U8)
  write_u16 : Slice Std.U8 → Std.Usize → Std.U16 →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_i16 : Slice Std.U8 → Std.Usize → Std.I16 →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_u32 : Slice Std.U8 → Std.Usize → Std.U32 →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_u64 : Slice Std.U8 → Std.Usize → Std.U64 →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_i64 : Slice Std.U8 → Std.Usize → Std.I64 →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_u128 : Slice Std.U8 → Std.Usize → Std.U128 →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_i128 : Slice Std.U8 → Std.Usize → Std.I128 →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_array32 : Slice Std.U8 → Std.Usize → Array Std.U8 32#usize →
    Result (core.result.Result Unit E × Slice Std.U8)
  write_u192 : Slice Std.U8 → Std.Usize → U192 → Result (core.result.Result Unit E × Slice Std.U8)
  encode_header : Slice Std.U8 → Array Std.U8 8#usize → Std.U8 → Std.U8 →
    Result (core.result.Result Unit E × Slice Std.U8)
  encode_prefix : Slice Std.U8 → Array Std.U8 32#usize → Std.U64 → Array Std.U8 32#usize →
    Array Std.U8 32#usize → Result (core.result.Result Unit E × Slice Std.U8)
  read_i16 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.I16 E)
  read_i64 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.I64 E)
  read_i128 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.I128 E)
  read_u192 : Slice Std.U8 → Std.Usize → Result (core.result.Result U192 E)
  require_zero : Slice Std.U8 → Std.Usize → Std.Usize → Result (core.result.Result Unit E)
  decode_header : Slice Std.U8 → Std.Usize → Array Std.U8 8#usize →
    Result (core.result.Result Unit E)
  u192_is_zero : U192 → Result Bool

/-- The statements, on every input. Each writer writes its bytes at its offset when they fit
    inside the output and refuses with `InvalidAccountData` otherwise; a number is written as its
    little-endian bytes, a signed number as the bytes of its two's complement. `write_u192` writes
    the three limbs in order at `off`, `off + 8` and `off + 16`, `encode_header` the magic, the
    layout version 1, the domain and the bump at 0, 8, 9 and 10, `encode_prefix` the market, the
    incarnation, the descriptor and its hash at 16, 48, 56 and 88; each stops at the first write
    that does not fit, after the writes before it. Each reader returns the little-endian value of
    its bytes when they are inside the input (signed: the two's complement reading; `read_u192`:
    the three limbs of its 24 bytes), and `InvalidAccountData` otherwise. `require_zero` accepts a
    range inside the input whose bytes are all zero; `decode_header` accepts an input of the given
    length that starts with the magic and the layout version 1; both refuse every other input with
    `InvalidAccountData`. `U192VNext::is_zero` answers whether the three limbs are zero. -/
structure Refines (m : Model) : Prop where
  limbs_len : ∀ u, (m.limbs u).length = 3
  limbs_lt : ∀ u, ∀ x ∈ m.limbs u, x < 2 ^ 64
  write_bytes : ∀ out off v, Writes m.code out [(off.val, vals v.val)] (m.write_bytes out off v)
  write_u8 : ∀ out off v, Writes m.code out [(off.val, [v.val])] (m.write_u8 out off v)
  write_u16 : ∀ out off v, Writes m.code out [(off.val, leBytes 2 v.val)] (m.write_u16 out off v)
  write_i16 : ∀ out off v,
    Writes m.code out [(off.val, leBytes 2 (twos 16 v.val))] (m.write_i16 out off v)
  write_u32 : ∀ out off v, Writes m.code out [(off.val, leBytes 4 v.val)] (m.write_u32 out off v)
  write_u64 : ∀ out off v, Writes m.code out [(off.val, leBytes 8 v.val)] (m.write_u64 out off v)
  write_i64 : ∀ out off v,
    Writes m.code out [(off.val, leBytes 8 (twos 64 v.val))] (m.write_i64 out off v)
  write_u128 : ∀ out off v,
    Writes m.code out [(off.val, leBytes 16 v.val)] (m.write_u128 out off v)
  write_i128 : ∀ out off v,
    Writes m.code out [(off.val, leBytes 16 (twos 128 v.val))] (m.write_i128 out off v)
  write_array32 : ∀ out off v,
    Writes m.code out [(off.val, vals v.val)] (m.write_array32 out off v)
  write_u192 : ∀ out off u,
    Writes m.code out (limbPieces off.val (m.limbs u)) (m.write_u192 out off u)
  encode_header : ∀ out magic d b,
    Writes m.code out (headerPieces (vals magic.val) d.val b.val) (m.encode_header out magic d b)
  encode_prefix : ∀ out market inc desc hash,
    Writes m.code out (prefixPieces (vals market.val) inc.val (vals desc.val) (vals hash.val))
      (m.encode_prefix out market inc desc hash)
  read_i16 : ∀ input off, ReadsAt m.code (·.val) (fun l => signed 16 (leNum l)) 2 input off
    (m.read_i16 input off) INVALID_DATA
  read_i64 : ∀ input off, ReadsAt m.code (·.val) (fun l => signed 64 (leNum l)) 8 input off
    (m.read_i64 input off) INVALID_DATA
  read_i128 : ∀ input off, ReadsAt m.code (·.val) (fun l => signed 128 (leNum l)) 16 input off
    (m.read_i128 input off) INVALID_DATA
  read_u192 : ∀ input off, ReadsAt m.code m.limbs
    (fun l => [leNum (l.take 8), leNum ((l.drop 8).take 8), leNum (l.drop 16)]) 24 input off
    (m.read_u192 input off) INVALID_DATA
  require_zero : ∀ input a b, Interface.Refines m.code (m.require_zero input a b) id
    (requireZero (vals input.val) a.val b.val)
  decode_header : ∀ input len magic, Interface.Refines m.code (m.decode_header input len magic) id
    (decodeHeader (vals input.val) len.val (vals magic.val))
  u192_is_zero : ∀ u, m.u192_is_zero u = ok ((m.limbs u).all (· == 0))

/-- `leNum` is the specification's `leValue` of the byte values. -/
theorem leNum_eq (l : List Std.U8) : leNum l = RealSpec.AccountsWrite.leValue (vals l) := by
  unfold leNum vals
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leValue, RealSpec.AccountsWrite.leValue, ih]

end Interface.AccountsWrite
