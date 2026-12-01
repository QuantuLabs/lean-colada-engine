/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Spec.OracleComposite

/-!
# Interface of the extracted functions of `oracle/composite.rs`

Interface of the extracted functions of `oracle/composite.rs` (programs/engine, program
candidate edba36ea, engine tree d8a4d29f): the composite layout and its two row offsets, the
membership length, the checked readers, the degraded class, the component span, the snapshot
age, the converter feed id, the identity bytes, the composite test, the notice kind and the
joint-observation facts. `Spec/OracleComposite.lean` holds the hand specification.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleComposite

/-- The byte values of a slice. -/
def vals (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- The extracted functions, with the error type of the extraction and its reading as a code, the
    extracted `Layout` with its reading as a `RealSpec.OracleComposite.Layout`, and the extracted
    `stored::FreshnessMode` with its reading as "live". -/
structure Model where
  E : Type
  code : E → Nat
  L : Type
  view : L → RealSpec.OracleComposite.Layout
  F : Type
  live : F → Bool
  row : L → Std.Usize → Result Std.Usize
  ring_at : L → Std.Usize → Result Std.Usize
  layout : Slice Std.U8 → Result (core.result.Result L E)
  membership_len : Slice Std.U8 → Result Std.Usize
  bad : Result E
  a32 : Slice Std.U8 → Std.Usize → Result (core.result.Result (Array Std.U8 32#usize) E)
  u16a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U16 E)
  u64a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  u128a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U128 E)
  classify_degraded : Slice Std.U8 → Result (core.result.Result Std.U8 E)
  component_span_ok : Slice Std.U8 → Std.U8 → Std.U64 → Std.U64 → Std.U64 →
    Result (core.result.Result Bool E)
  snapshot_age_ok : Slice Std.U8 → Slice Std.U8 → Std.U8 → Std.U8 → Std.U64 → Std.U16 → F →
    Bool → Result (core.result.Result Bool E)
  conversion_feed_id : Slice Std.U8 →
    Result (core.result.Result (Option (Array Std.U8 32#usize)) E)
  identity : Slice Std.U8 → Result (core.result.Result (Slice Std.U8 × Slice Std.U8) E)
  is_csp : Slice Std.U8 → Result Bool
  notice_kind : Slice Std.U8 → Result Std.U8
  facts : Slice Std.U8 → Result (Array Std.U8 11#usize)

/-- On every input unless a condition is written: the freshness type has exactly the two modes;
    the two row offsets return (never panic) their specification when it fits a `usize`; `layout`,
    `classify_degraded`, `component_span_ok`, `snapshot_age_ok`, `conversion_feed_id` and
    `identity` return their specification, each refusal as `InvalidAccountData`;
    `classify_degraded` panics (index out of bounds) on an account of at most 109 bytes that
    passes the header test; `membership_len` returns its specification on at least 16 bytes;
    `bad` is `InvalidAccountData`; the readers return the little-endian value (`a32` the bytes)
    at the offset when they are inside the data, `InvalidAccountData` otherwise, when the end
    offset fits a `usize`; `is_csp` and `notice_kind` return their specification; `facts`
    returns its specification on the bytes it reads. -/
structure Refines (m : Model) : Prop where
  live_inj : ∀ x y, m.live x = m.live y → x = y
  live_onto : ∀ b, ∃ x, m.live x = b
  row : ∀ l r, RealSpec.OracleComposite.row (m.view l) r.val ≤ Usize.max →
    ∃ v, m.row l r = ok v ∧ v.val = RealSpec.OracleComposite.row (m.view l) r.val
  ring_at : ∀ l r, RealSpec.OracleComposite.ringAt (m.view l) r.val ≤ Usize.max →
    ∃ v, m.ring_at l r = ok v ∧ v.val = RealSpec.OracleComposite.ringAt (m.view l) r.val
  layout : ∀ x, Interface.Refines m.code (m.layout x) m.view
    (RealSpec.OracleComposite.layout (vals x))
  membership_len : ∀ d, 16 ≤ d.val.length →
    ∃ v, m.membership_len d = ok v ∧ v.val = RealSpec.OracleComposite.membershipLen (vals d)
  bad : ∃ e, m.bad = ok e ∧ m.code e = RealSpec.OracleComposite.BAD
  a32 : ∀ x p, p.val + 32 ≤ Usize.max →
    ReadsAt m.code (fun a => a.val.map (·.val)) (fun l => l.map (·.val)) 32 x p (m.a32 x p)
      RealSpec.OracleComposite.BAD
  u16a : ∀ x p, p.val + 2 ≤ Usize.max →
    ReadsAt m.code (·.val) leNum 2 x p (m.u16a x p) RealSpec.OracleComposite.BAD
  u64a : ∀ x p, p.val + 8 ≤ Usize.max →
    ReadsAt m.code (·.val) leNum 8 x p (m.u64a x p) RealSpec.OracleComposite.BAD
  u128a : ∀ x p, p.val + 16 ≤ Usize.max →
    ReadsAt m.code (·.val) leNum 16 x p (m.u128a x p) RealSpec.OracleComposite.BAD
  classify_degraded : ∀ x,
    ¬ (x.val.length ≤ 109 ∧ RealSpec.OracleComposite.cspHeader (vals x)) →
    Interface.Refines m.code (m.classify_degraded x) (·.val)
      (RealSpec.OracleComposite.classifyDegraded (vals x))
  classify_degraded_panics : ∀ x, x.val.length ≤ 109 →
    RealSpec.OracleComposite.cspHeader (vals x) → m.classify_degraded x = fail .arrayOutOfBounds
  component_span_ok : ∀ csp count oldest published maxSpan,
    Interface.Refines m.code (m.component_span_ok csp count oldest published maxSpan) id
      (RealSpec.OracleComposite.componentSpanOk (vals csp) count.val oldest.val published.val
        maxSpan.val)
  snapshot_age_ok : ∀ csp cfc count degraded slot policyAge fr carried,
    Interface.Refines m.code (m.snapshot_age_ok csp cfc count degraded slot policyAge fr carried)
      id (RealSpec.OracleComposite.snapshotAgeOk (vals csp) (vals cfc) count.val degraded.val
        slot.val policyAge.val (m.live fr) carried)
  conversion_feed_id : ∀ x, Interface.Refines m.code (m.conversion_feed_id x)
    (Option.map (fun a => a.val.map (·.val))) (RealSpec.OracleComposite.conversionFeedId (vals x))
  identity : ∀ x, Interface.Refines m.code (m.identity x) (fun p => (vals p.1, vals p.2))
    (RealSpec.OracleComposite.identity (vals x))
  is_csp : ∀ x, m.is_csp x = ok (RealSpec.OracleComposite.isCsp (vals x))
  notice_kind : ∀ x, ∃ v, m.notice_kind x = ok v ∧
    v.val = RealSpec.OracleComposite.noticeKind (vals x)
  facts : ∀ s, RealSpec.OracleComposite.factsLen (vals s) ≤ s.val.length →
    ∃ a, m.facts s = ok a ∧ a.val.map (·.val) = RealSpec.OracleComposite.facts (vals s)

end Interface.OracleComposite
