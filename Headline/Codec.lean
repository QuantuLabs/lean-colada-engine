/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Codec

/-!
# Headline theorems on the extracted account codecs

Headline theorems on the extracted account codecs, from `Interface.Codec`.

Rust source: `state/orders.rs` and `state/matcher.rs` under `programs/engine/src` at commit
8f7606dd, as `Interface.Codec` gives it.

The theorems take the `Refines` statements of `Interface.Codec` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Codec
open Interface.Codec

variable {m : Model}

/-- An order frontier encoded by `encode` decodes back to itself. -/
theorem frontier_decode_encode (h : Refines m) {v : m.Frontier} {out : Array Std.U8 192#usize}
    (he : m.frontier_encode v = ok (.Ok out)) : m.frontier_decode out.to_slice = ok (.Ok v) :=
  h.frontier_round_trip v out he _ (by simp [Array.to_slice, Slice.from_val])

/-- Two order frontiers that `encode` accepts with the same bytes are the same frontier. -/
theorem frontier_encode_injective (h : Refines m) {v w : m.Frontier} {out : Array Std.U8 192#usize}
    (hv : m.frontier_encode v = ok (.Ok out)) (hw : m.frontier_encode w =
        ok (.Ok out)) : v = w := by
  have h1 := frontier_decode_encode h hv
  rw [frontier_decode_encode h hw] at h1
  have h2 := Result.ok_injective h1
  cases h2
  rfl

/-- A position order index encoded by `encode` decodes back to itself. -/
theorem position_decode_encode (h : Refines m) {v : m.Position} {out : Array Std.U8 240#usize}
    (he : m.position_encode v = ok (.Ok out)) : m.position_decode out.to_slice = ok (.Ok v) :=
  h.position_round_trip v out he _ (by simp [Array.to_slice, Slice.from_val])

/-- Two position order indexes that `encode` accepts with the same bytes are the same index. -/
theorem position_encode_injective (h : Refines m) {v w : m.Position} {out : Array Std.U8 240#usize}
    (hv : m.position_encode v = ok (.Ok out)) (hw : m.position_encode w =
        ok (.Ok out)) : v = w := by
  have h1 := position_decode_encode h hv
  rw [position_decode_encode h hw] at h1
  have h2 := Result.ok_injective h1
  cases h2
  rfl

end Headline.Codec
