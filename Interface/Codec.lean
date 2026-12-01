/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Array
public import Aeneas.Std.Slice

/-!
# Interface of the account codecs of `state/orders.rs` and the byte helpers of `state/matcher.rs`

Interface of the extracted account codecs of `state/orders.rs` and the byte writers and readers
of `state/matcher.rs`, programs/engine at commit 8f7606dd: `OrderFrontierVNext::encode`/`decode`,
`PositionOrdersVNext::encode`/`decode`, and `put_*`/`*_at` for u16, u32, u64, u128, i32, i64.
The two account types are abstract: only the round trips are stated.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Codec

/-- The extracted functions; `Frontier` and `Position` are the two account types, `E` the error
    type of the extraction. -/
structure Model where
  E : Type
  Frontier : Type
  Position : Type
  frontier_encode : Frontier → Result (core.result.Result (Array Std.U8 192#usize) E)
  frontier_decode : Slice Std.U8 → Result (core.result.Result Frontier E)
  position_encode : Position → Result (core.result.Result (Array Std.U8 240#usize) E)
  position_decode : Slice Std.U8 → Result (core.result.Result Position E)
  put_u16 : Slice Std.U8 → Std.Usize → Std.U16 → Result (Slice Std.U8)
  u16_at : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U16 E)
  put_u32 : Slice Std.U8 → Std.Usize → Std.U32 → Result (Slice Std.U8)
  u32_at : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U32 E)
  put_u64 : Slice Std.U8 → Std.Usize → Std.U64 → Result (Slice Std.U8)
  u64_at : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  put_u128 : Slice Std.U8 → Std.Usize → Std.U128 → Result (Slice Std.U8)
  u128_at : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U128 E)
  put_i32 : Slice Std.U8 → Std.Usize → Std.I32 → Result (Slice Std.U8)
  i32_at : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.I32 E)
  put_i64 : Slice Std.U8 → Std.Usize → Std.I64 → Result (Slice Std.U8)
  i64_at : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.I64 E)

/-- When `encode` accepts a value, `decode` of the bytes it returns gives the value back; a value
    written at an offset inside the data is read back at that offset. -/
structure Refines (m : Model) : Prop where
  frontier_round_trip : ∀ (v : m.Frontier) (out : Array Std.U8 192#usize),
    m.frontier_encode v = ok (.Ok out) → ∀ input : Slice Std.U8, input.val = out.val →
      m.frontier_decode input = ok (.Ok v)
  position_round_trip : ∀ (v : m.Position) (out : Array Std.U8 240#usize),
    m.position_encode v = ok (.Ok out) → ∀ input : Slice Std.U8, input.val = out.val →
      m.position_decode input = ok (.Ok v)
  u16_round_trip : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.U16),
    off.val + 2 ≤ out.val.length → ∃ out', m.put_u16 out off v = ok out' ∧
        m.u16_at out' off = ok (.Ok v)
  u32_round_trip : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.U32),
    off.val + 4 ≤ out.val.length → ∃ out', m.put_u32 out off v = ok out' ∧
        m.u32_at out' off = ok (.Ok v)
  u64_round_trip : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.U64),
    off.val + 8 ≤ out.val.length → ∃ out', m.put_u64 out off v = ok out' ∧
        m.u64_at out' off = ok (.Ok v)
  u128_round_trip : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.U128),
    off.val + 16 ≤ out.val.length →
      ∃ out', m.put_u128 out off v = ok out' ∧ m.u128_at out' off = ok (.Ok v)
  i32_round_trip : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.I32),
    off.val + 4 ≤ out.val.length → ∃ out', m.put_i32 out off v = ok out' ∧
        m.i32_at out' off = ok (.Ok v)
  i64_round_trip : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.I64),
    off.val + 8 ≤ out.val.length → ∃ out', m.put_i64 out off v = ok out' ∧
        m.i64_at out' off = ok (.Ok v)

end Interface.Codec
