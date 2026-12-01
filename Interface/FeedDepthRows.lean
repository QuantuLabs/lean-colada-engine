/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic
public import Interface.OracleEvidence
public import Spec.FeedDepthRows
/-!
# Interface of the rows of `feed_depth_usd` in `oracle/admission.rs`

`feed_depth_row` (`programs/engine/src/oracle/admission.rs:95`) and `feed_depth_rows` (:78), at
the program commit 5b65de6c (engine tree 35112c97), with the signatures Aeneas gives them, and
`Refines` on every input. `feed_depth_row` panics with an integer overflow exactly when the end of
the row's ring, `ringAt r + RING_LEN`, passes the usize maximum, and otherwise returns `row` of
`Spec/OracleFeedDepth.lean`. `feed_depth_rows` panics with an integer overflow exactly where
`rowsAt` of `Spec/FeedDepthRows.lean` is `none`, and otherwise returns its answer. The data are
read as the list of their byte values (`Interface.OracleEvidence.bytes`), an error as its code.
This file states the properties; it does not prove them and does not establish what the caller
passes.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.FeedDepthRows
open Spec.OracleFeedDepth (row ringAt RING_LEN)
open RealSpec.FeedDepthRows (rowsAt)

/-- The two functions as Aeneas extracts them, with the error type `E` of the extraction
    (`EngineError`) and its reading `code` as a number. -/
structure Model where
  E : Type
  code : E → Nat
  feed_depth_row : Slice Std.U8 → Std.Usize → Std.U64 → Std.U64 →
    Result (core.result.Result (Option Std.U128) E)
  feed_depth_rows : Slice Std.U8 → Std.Usize → Std.U64 → Std.U64 → Std.U128 →
    Result (core.result.Result (Std.U128 × Std.Usize) E)

/-- On every input: `feed_depth_row` overflows exactly past the usize maximum and otherwise
    answers `row`; `feed_depth_rows` overflows exactly where `rowsAt` is `none` and otherwise
    answers `rowsAt` over the rows `0 .. n` from the depth `d` and the count 0. -/
structure Refines (m : Model) : Prop where
  feed_depth_row : ∀ x r mask minEnd,
    if Usize.max < ringAt r.val + RING_LEN then
      m.feed_depth_row x r mask minEnd = fail .integerOverflow
    else Interface.Refines m.code (m.feed_depth_row x r mask minEnd) (Option.map (·.val))
      (row (Interface.OracleEvidence.bytes x) mask.val minEnd.val r.val)
  feed_depth_rows : ∀ x n mask minEnd d,
    match rowsAt Usize.max (Interface.OracleEvidence.bytes x) mask.val minEnd.val 0 n.val d.val 0
    with
    | none => m.feed_depth_rows x n mask minEnd d = fail .integerOverflow
    | some s => Interface.Refines m.code (m.feed_depth_rows x n mask minEnd d)
        (fun p => (p.1.val, p.2.val)) s

end Interface.FeedDepthRows
