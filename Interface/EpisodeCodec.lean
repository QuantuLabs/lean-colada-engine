/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Spec.EpisodeCodec
public import Aeneas.Std.Array

/-!
# Interface of the extracted codec of the episode record, `state/episode.rs`

Interface of the extracted codec of the episode record, `state/episode.rs` (programs/engine at the
program candidate d8a4d29f): `VNextEpisodeCarry::encode` (episode.rs:38),
`VNextEpisodeCarry::decode` (episode.rs:84), `VNextEpisodeCarry::net_pnl_quote_e6`
(episode.rs:118) and the reader `read_array` (episode.rs:127). The record type is abstract and
read through `view` as a `Spec.EpisodeCodec.Record`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.EpisodeCodec

/-- The extracted functions, with the error type of the extraction and its reading as a code; `R`
    is the record type and `view` its reading. -/
structure Model where
  E : Type
  code : E → Nat
  R : Type
  view : R → Spec.EpisodeCodec.Record
  encode : R → Result (core.result.Result (Array Std.U8 256#usize) E)
  decode : Slice Std.U8 → Result (core.result.Result R E)
  net_pnl_quote_e6 : R → Result (core.result.Result Std.I128 E)
  read_array : Slice Std.U8 → Std.Usize → Result (core.result.Result (Array Std.U8 32#usize) E)

/-- The statements. `encode` returns (never panics) the answer of `Spec.EpisodeCodec.encode` on
    the record read, its bytes as byte values; `decode` returns (never panics) the answer of
    `Spec.EpisodeCodec.decode` on the byte values of its input. Two records read the same are the
    same record, and every record read fits the Rust types of the fields. `net_pnl_quote_e6`
    returns `Spec.EpisodeCodec.netPnl` of the record read, never an error. `read_array`, when
    `offset + 32` is at most `usize::MAX`, returns the 32 bytes at the offset when they are inside
    the input, and `InvalidAccountData` otherwise. -/
structure Refines (m : Model) : Prop where
  encode : ∀ x, Interface.Refines m.code (m.encode x) (fun a => a.val.map (·.val))
    (Spec.EpisodeCodec.encode (m.view x))
  decode : ∀ b, Interface.Refines m.code (m.decode b) m.view
    (Spec.EpisodeCodec.decode (b.val.map (·.val)))
  view_inj : ∀ x y, m.view x = m.view y → x = y
  view_fits : ∀ x, Spec.EpisodeCodec.Fits (m.view x)
  net_pnl : ∀ x, Interface.Refines m.code (m.net_pnl_quote_e6 x) (·.val)
    (.ok (Spec.EpisodeCodec.netPnl (m.view x)))
  read_array : ∀ input off, off.val + 32 ≤ Usize.max →
    ReadsAt m.code (·.val) id 32 input off (m.read_array input off)
      Spec.EpisodeCodec.INVALID_ACCOUNT_DATA

end Interface.EpisodeCodec
