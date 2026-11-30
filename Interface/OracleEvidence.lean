/-
  Interface of the extracted functions of `oracle/evidence.rs` (programs/engine, program candidate
  edba36ea, engine tree d8a4d29f, from the source copy with the forms of lane-p10/RUST-FORMS.md): the
  membership record length, the dual and compact descriptors, the dual decision, the evidence
  record, the snapshot's agreement with it, the converter block, its degraded publication and its
  leg, the oldest contributor ring slot, the layout and the live depth. `Spec/OracleEvidence.lean`
  holds the hand specification.
-/
module
public import Interface.Bytes
public import Spec.OracleEvidence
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
def evidenceR (p : Option Std.U128 × Option (Std.U32 × Std.U32)) : Option Nat × Option (Nat × Nat) :=
  (p.1.map (·.val), p.2.map (fun q => (q.1.val, q.2.val)))

end Interface.OracleEvidence
