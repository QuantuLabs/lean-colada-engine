/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Spec.OracleEvidence

/-!
# Interface of the extracted functions of `oracle/evidence.rs`

Interface of the extracted functions of `oracle/evidence.rs` (programs/engine, program candidate
edba36ea, engine tree d8a4d29f, from the source copy with the forms of lane-p10/RUST-FORMS.md): the
membership record length, the dual and compact descriptors, the dual decision, the evidence
record, the snapshot's agreement with it, the converter block, its degraded publication and its
leg, the oldest contributor ring slot, the layout and the live depth. `Spec/OracleEvidence.lean`
holds the hand specification.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleEvidence
open RealSpec.OracleEvidence

/-- The byte values of a slice. -/
def bytes (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- A Rust `Result` whose error has a type of its own, read through `f` and `g`. -/
def readE {T E V W : Type} (f : T → V) (g : E → W) : core.result.Result T E → Except W V
  | .Ok v => .ok (f v)
  | .Err e => .error (g e)

/-- The extracted functions, with the error type of the extraction and its reading as a code, and
    the types of `ClassicConverter`, `ConverterLeg`, `ConverterRefusal` and `Geometry` of the
    extraction with their reading as the specification's records. -/
structure Model where
  E : Type
  code : E → Nat
  Conv : Type
  conv : Conv → Converter
  LegT : Type
  leg : LegT → Leg
  Ref : Type
  refusal : Ref → Refusal
  Geo : Type
  geom : Geo → Geom
  membership_len : Slice Std.U8 → Result Std.Usize
  dual_descriptor : Slice Std.U8 → Result (core.result.Result Bool E)
  compact_dlmm_descriptor : Slice Std.U8 → Result Bool
  dual_decision : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result (core.result.Result Bool E)
  evidence : Slice Std.U8 → Slice Std.U8 → Std.U64 → Std.I64 → Std.U16 → Std.U16 → Std.I64 →
    Result (core.result.Result (Option Std.U128 × Option (Std.U32 × Std.U32)) E)
  snapshot_matches : Slice Std.U8 → Slice Std.U8 → Std.U64 → Std.U64 → Bool →
    Result (core.result.Result Unit E)
  classic_converter_at : Slice Std.U8 → Result (core.result.Result Std.Usize E)
  degraded_converter : Slice Std.U8 → Array Std.U8 32#usize → Std.U64 → Std.U64 → Std.U16 →
    Array Std.U8 32#usize → Result (core.result.Result Conv E)
  classic_converter_leg : Slice Std.U8 → Conv → Bool → Result (core.result.Result LegT Ref)
  contributor_ring_slot : Slice Std.U8 → Geo → Std.Usize → Slice Std.U8 → Std.U64 →
    Result (core.result.Result (Std.U64 × Std.U64) E)
  layout : Slice Std.U8 → Std.Usize → Std.Usize → Result (core.result.Result Geo E)
  classic_live_depth : Slice Std.U8 → Result (core.result.Result Std.U128 E)

/-- The returned pair of `evidence` read as numbers: the floor and the support. -/
def evidenceR (p : Option Std.U128 × Option (Std.U32 × Std.U32)) : Option Nat × Option
    (Nat × Nat) :=
  (p.1.map (·.val), p.2.map (fun q => (q.1.val, q.2.val)))

/-- The returned pair of `contributor_ring_slot` read as numbers. -/
def pairR (p : Std.U64 × Std.U64) : Nat × Nat := (p.1.val, p.2.val)

/-- On the stated domains: `membership_len` returns `membershipLen` on descriptors of 16 bytes or
    more; `dual_descriptor`, `compact_dlmm_descriptor`, `classic_converter_at` and
    `classic_converter_leg` return their specification on every input; `dual_decision` on records
    of 8 bytes or more; `evidence` on records of 80 bytes or more and snapshots of 472 bytes or
    more; `snapshot_matches` on snapshots of 472 bytes or more and records of 80 bytes or more.
    Each returns (never panics). -/
structure Refines (m : Model) : Prop where
  membership_len : ∀ d : Slice Std.U8, 16 ≤ d.val.length →
    ∃ v, m.membership_len d = ok v ∧ v.val = membershipLen (bytes d)
  dual_descriptor : ∀ d, Interface.Refines m.code (m.dual_descriptor d) id
      (dualDescriptor (bytes d))
  compact_dlmm_descriptor : ∀ d, m.compact_dlmm_descriptor d = ok (compactDlmm (bytes d))
  dual_decision : ∀ d tuple ev : Slice Std.U8, 8 ≤ ev.val.length →
    Interface.Refines m.code (m.dual_decision d tuple ev) id
      (dualDecision (bytes d) (bytes tuple) (bytes ev))
  evidence : ∀ (ev snap : Slice Std.U8) (nowSlot : Std.U64) (now : Std.I64)
      (maxAge maxConf : Std.U16)
    (maxQuiet : Std.I64), 80 ≤ ev.val.length → 472 ≤ snap.val.length →
    Interface.Refines m.code (m.evidence ev snap nowSlot now maxAge maxConf maxQuiet) evidenceR
      (evidence (bytes ev) (bytes snap) nowSlot.val now.val maxAge.val maxConf.val maxQuiet.val)
  snapshot_matches : ∀ (s ev : Slice Std.U8) (revision slot : Std.U64) (converter : Bool),
    472 ≤ s.val.length → 80 ≤ ev.val.length →
    Interface.Refines m.code (m.snapshot_matches s ev revision slot converter) id
      (snapshotMatches (bytes s) (bytes ev) revision.val slot.val converter)
  classic_converter_at : ∀ x,
    Interface.Refines m.code (m.classic_converter_at x) (·.val) (classicConverterAt (bytes x))
  classic_converter_leg : ∀ (x : Slice Std.U8) (c : m.Conv) (livePoint : Bool),
    ∃ r, m.classic_converter_leg x c livePoint = ok r ∧
      readE m.leg m.refusal r = classicConverterLeg (bytes x) (m.conv c) livePoint

/-- `degraded_converter` returns `degradedConverter` on every input (never panics). -/
def RefinesDegraded (m : Model) : Prop :=
  ∀ (x : Slice Std.U8) (feed : Array Std.U8 32#usize) (publicationSlot carriedSlot : Std.U64)
    (maxAge : Std.U16) (quoteMint : Array Std.U8 32#usize),
    Interface.Refines m.code (m.degraded_converter x feed publicationSlot
        carriedSlot maxAge quoteMint)
      m.conv (degradedConverter (bytes x) (feed.val.map (·.val)) publicationSlot.val carriedSlot.val
        maxAge.val (quoteMint.val.map (·.val)))

/-- `contributor_ring_slot` over the first `n` rows of a geometry, `n` at most 10 (the rows of a
    `Geometry`), when each of these rows' rings (the 944 bytes from the row's start) is inside the
    account, returns `contributorRingSlot` of their offsets (never panics). -/
def RefinesRingSlot (m : Model) : Prop :=
  ∀ (x : Slice Std.U8) (g : m.Geo) (n : Std.Usize) (s : Slice Std.U8) (nowSlot : Std.U64),
    n.val ≤ 10 → (∀ r, r < n.val → ((m.geom g).rows[r]!).1 + 944 ≤ x.val.length) →
    Interface.Refines m.code (m.contributor_ring_slot x g n s nowSlot) pairR
      (contributorRingSlot (bytes x) (((m.geom g).rows.take n.val).map (·.1)) (bytes s) nowSlot.val)

/-- `layout` of a feed with at most 10 rows in all (the rows of a `Geometry`), on an account of at
    most 10 MiB (the Solana maximum, which keeps the cursor inside `usize`), returns `layout`
    (never panics). -/
def RefinesLayout (m : Model) : Prop :=
  ∀ (x : Slice Std.U8) (n s : Std.Usize), n.val + s.val ≤ 10 → x.val.length ≤ 10485760 →
    Interface.Refines m.code (m.layout x n s) m.geom (layout (bytes x) n.val s.val)

/-- `classic_live_depth` on an account of 651 bytes to 10 MiB whose row counts (bytes 649 and 650)
    add up to at most 10 returns `classicLiveDepth` (never panics). -/
def RefinesLiveDepth (m : Model) : Prop :=
  ∀ x : Slice Std.U8, 650 < x.val.length → x.val.length ≤ 10485760 →
    (bytes x)[649]! + (bytes x)[650]! ≤ 10 →
    Interface.Refines m.code (m.classic_live_depth x) (·.val) (classicLiveDepth (bytes x))

end Interface.OracleEvidence
