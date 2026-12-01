/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.OracleEvidence
public import Spec.OracleEvidenceTotal
/-!
# The extracted functions of `oracle/evidence.rs` on every input

The statement shape for the functions of `programs/engine/src/oracle/evidence.rs` at program
commit 5b65de6c (engine tree 35112c97) on every input, against the specifications of
`Spec/OracleEvidenceTotal.lean`: a `Stop` of the specification is the matching failure of the
extracted function (`Stop.index`: `arrayOutOfBounds`; `Stop.range`: `panic`; `Stop.overflow`:
`integerOverflow`), and an answer of the specification is returned as in `Interface.Refines`.

`Total` gathers one such statement per function over the model of
`Interface/OracleEvidence.lean`. Nothing in this file is extracted; the instances are proven
against the extraction outside the repository.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleEvidenceTotal
open RealSpec.OracleEvidence RealSpec.OracleEvidenceTotal Interface.OracleEvidence

/-- The failure of an extracted function that each `Stop` of the specification stands for: an
    index outside a slice or an array, a range outside a slice (the range indexing of the Rust
    core library panics), an arithmetic overflow. -/
def stopErr : Stop → Error
  | .index => .arrayOutOfBounds
  | .range => .panic
  | .overflow => .integerOverflow

/-- `x` answers `s` for its input: a stop of `s` is the matching failure of `x`; an answer of `s`
    is returned by `x`, read through `code` and `f` as in `Interface.Refines`. -/
def RefinesTotal {T E V : Type} (code : E → Nat) (x : Result (core.result.Result T E))
    (f : T → V) (s : Except Stop (Except Nat V)) : Prop :=
  match s with
  | .error e => x = fail (stopErr e)
  | .ok a => Interface.Refines code x f a

/-- `x` answers the value `s` for its input: a stop of `s` is the matching failure of `x`; a
    value of `s` is returned by `x`, read through `f`. -/
def ValueTotal {T V : Type} (x : Result T) (f : T → V) (s : Except Stop V) : Prop :=
  match s with
  | .error e => x = fail (stopErr e)
  | .ok a => ∃ v, x = ok v ∧ f v = a

/-- For every input, each function of `m` answers its specification of
    `Spec/OracleEvidenceTotal.lean`; `Usize.max` is the largest `usize` of the extraction. -/
structure Total (m : Model) : Prop where
  membership_len : ∀ d, ValueTotal (m.membership_len d) (·.val) (membershipLenTotal (bytes d))
  dual_decision : ∀ d tuple ev, RefinesTotal m.code (m.dual_decision d tuple ev) id
    (dualDecisionTotal (bytes d) (bytes tuple) (bytes ev))
  evidence : ∀ (ev snap : Slice Std.U8) (nowSlot : Std.U64) (now : Std.I64)
    (maxAge maxConf : Std.U16) (maxQuiet : Std.I64),
    RefinesTotal m.code (m.evidence ev snap nowSlot now maxAge maxConf maxQuiet) evidenceR
      (evidenceTotal (bytes ev) (bytes snap) nowSlot.val now.val maxAge.val maxConf.val
        maxQuiet.val)
  snapshot_matches : ∀ (s ev : Slice Std.U8) (revision slot : Std.U64) (converter : Bool),
    RefinesTotal m.code (m.snapshot_matches s ev revision slot converter) id
      (snapshotMatchesTotal (bytes s) (bytes ev) revision.val slot.val converter)
  layout : ∀ (x : Slice Std.U8) (n s : Std.Usize),
    RefinesTotal m.code (m.layout x n s) m.geom (layoutTotal Usize.max (bytes x) n.val s.val)
  contributor_ring_slot : ∀ (x : Slice Std.U8) (g : m.Geo) (n : Std.Usize) (s : Slice Std.U8)
    (nowSlot : Std.U64),
    RefinesTotal m.code (m.contributor_ring_slot x g n s nowSlot) pairR
      (contributorRingSlotTotal Usize.max (bytes x) ((m.geom g).rows.map (·.1)) n.val
        (bytes s) nowSlot.val)
  classic_live_depth : ∀ x : Slice Std.U8,
    RefinesTotal m.code (m.classic_live_depth x) (·.val) (classicLiveDepthTotal (bytes x))

end Interface.OracleEvidenceTotal
