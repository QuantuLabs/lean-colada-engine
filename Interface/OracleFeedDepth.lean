/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Slice
public import Spec.OracleFeedDepth

/-!
# Interface of `feed_depth_usd` and `live_cap` of `oracle::admission`

Interface of the extracted USD depth of a classic feed and live trade-time cap of a
quality-admitted FeedOI of `oracle::admission` (programs/engine/src/oracle/admission.rs:59, :90,
engine tree d8a4d29f): `feed_depth_usd` and `live_cap`. `oracle::evidence::classic_live_depth` is
a field of the model: the statements hold for every answer it returns. The extraction is made
from a copy of the engine whose row loop calls two helper functions (`NOTES.md`, section 4,
item 17; `classic_live_depth` and `layout` from the forms of item 21).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleFeedDepth

/-- The byte values of a slice of bytes. -/
def vals (x : Slice Std.U8) : List Nat := x.val.map (·.val)

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  classic_live_depth : Slice Std.U8 → Result (core.result.Result Std.U128 E)
  feed_depth_usd : Slice Std.U8 → Std.U64 → Result (core.result.Result (Std.U128 × Std.Usize) E)
  live_cap : Slice Std.U8 → Result (core.result.Result Std.U128 E)

/-- For every data `x` on which `classic_live_depth` returns an answer `r` (a depth, or an error),
    `feed_depth_usd x minEnd` returns (never panics, never fails an arithmetic check)
    `Spec.OracleFeedDepth.feedDepthUsd` of that answer and of the bytes of `x`, and
    `live_cap x` returns `Spec.OracleFeedDepth.liveCap` of them. -/
structure Refines (m : Model) : Prop where
  feed_depth_usd : ∀ (x : Slice Std.U8) (minEnd : Std.U64) (r : core.result.Result Std.U128 m.E),
    m.classic_live_depth x = ok r →
    Interface.Refines m.code (m.feed_depth_usd x minEnd) (fun p => (p.1.val, p.2.val))
      (Spec.OracleFeedDepth.feedDepthUsd (Interface.readR m.code (·.val) r) (vals x)
        minEnd.val)
  live_cap : ∀ (x : Slice Std.U8) (r : core.result.Result Std.U128 m.E),
    m.classic_live_depth x = ok r →
    Interface.Refines m.code (m.live_cap x) (·.val)
      (Spec.OracleFeedDepth.liveCap (Interface.readR m.code (·.val) r) (vals x))

end Interface.OracleFeedDepth
