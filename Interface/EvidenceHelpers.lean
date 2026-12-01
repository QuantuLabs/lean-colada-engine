/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.OracleEvidence
public import Spec.EvidenceHelpers
/-!
# Interface of the condition helpers of `oracle/evidence.rs`

The fourteen helper functions of `programs/engine/src/oracle/evidence.rs` at the program commit
5b65de6c (engine tree 35112c97) that `evidence` (:189) and `snapshot_matches` (:269) call, with
the signatures Aeneas gives them, and `Refines`: on every input each one returns the answer of its
specification (`Spec/OracleEvidence.lean`, `Spec/EvidenceHelpers.lean`), returns the error of its
specification, or panics where its specification says it panics. A byte string is read as the
list of its byte values (`Interface.OracleEvidence.bytes`), an error as its code. This file states
the properties; it does not prove them and does not establish what the callers pass.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.EvidenceHelpers
open RealSpec.OracleEvidence RealSpec.EvidenceHelpers
open Interface.OracleEvidence (bytes)

/-- A `bool` helper `x` panics with an index outside a slice (`fail .arrayOutOfBounds`) when `s`
    is `none`, and otherwise returns `s`'s answer. -/
def RefinesB (x : Result Bool) (s : Option Bool) : Prop :=
  match s with
  | none => x = fail .arrayOutOfBounds
  | some b => x = ok b

/-- A helper `x` that returns a Rust `Result` panics with an index outside a slice
    (`fail .arrayOutOfBounds`) when `s` is `none`, and otherwise returns and its `Result` reads as
    `s`'s answer (`Interface.Refines`). -/
def RefinesP {T E V : Type} (code : E → Nat) (x : Result (core.result.Result T E)) (f : T → V)
    (s : Option (Except Nat V)) : Prop :=
  match s with
  | none => x = fail .arrayOutOfBounds
  | some s => Interface.Refines code x f s

/-- The fourteen helpers as Aeneas extracts them (evidence.rs lines 165 to 302), with the error
    type `E` of the extraction (`EngineError`) and its reading `code` as a number. -/
structure Model where
  E : Type
  code : E → Nat
  dual_shape : Std.U8 → Std.U8 → Std.U8 → Std.U8 → Result Bool
  ev_native_quiet_bad : Std.U8 → Std.I64 → Std.I64 → Std.I64 → Result Bool
  ev_point_bad : Std.U8 → Std.U64 → Std.U64 → Std.U128 → Result Bool
  ev_sampled_bad : Std.U8 → Std.I64 → Std.I64 → Result Bool
  ev_quiet_bad : Slice Std.U8 → Std.U8 → Std.I64 → Std.U64 → Std.U16 →
    Result (core.result.Result Bool E)
  ev_floor_missing : Std.U8 → Std.U128 → Result Bool
  ev_floor_unbacked : Slice Std.U8 → Std.U8 → Std.U128 → Result (core.result.Result Bool E)
  ev_band_unsupported : Std.U8 → Result Bool
  ev_support_bad : Std.U8 → Std.I64 → Std.I64 → Std.I64 → Result Bool
  ev_span_unsupported : Std.U8 → Std.I64 → Std.I64 → Result Bool
  ev_band_above : Slice Std.U8 → Std.U8 → Std.U16 → Result (core.result.Result Bool E)
  sm_converter_point : Slice Std.U8 → Bool → Result Bool
  sm_floor_differs : Slice Std.U8 → Slice Std.U8 → Bool → Result (core.result.Result Bool E)
  sm_sampled_differs : Slice Std.U8 → Slice Std.U8 → Bool → Result Bool

/-- On every input: the eight helpers that read no bytes return their term of
    `Spec/OracleEvidence.lean` (never panic); `ev_quiet_bad` and `ev_band_above` return
    `quietBadAt` and `bandAboveAt` (never panic); `ev_floor_unbacked`, `sm_converter_point`,
    `sm_floor_differs` and `sm_sampled_differs` return `floorUnbackedAt`, `converterPointAt`,
    `floorDiffersAt` and `sampledDiffersAt`, and panic exactly where those are `none`. -/
structure Refines (m : Model) : Prop where
  dual_shape : ∀ a b e k, m.dual_shape a b e k = ok (dualShape a.val b.val e.val k.val)
  ev_native_quiet_bad : ∀ flags now fin maxQuiet,
    m.ev_native_quiet_bad flags now fin maxQuiet =
      ok (nativeQuietBad flags.val now.val fin.val maxQuiet.val)
  ev_point_bad : ∀ flags ring nowSlot floor,
    m.ev_point_bad flags ring nowSlot floor =
      ok (pointBad flags.val ring.val nowSlot.val floor.val)
  ev_sampled_bad : ∀ flags now fin,
    m.ev_sampled_bad flags now fin = ok (sampledBad flags.val now.val fin.val)
  ev_quiet_bad : ∀ ev flags now nowSlot maxAge,
    Interface.Refines m.code (m.ev_quiet_bad ev flags now nowSlot maxAge) id
      (quietBadAt (bytes ev) flags.val now.val nowSlot.val maxAge.val)
  ev_floor_missing : ∀ flags floor,
    m.ev_floor_missing flags floor = ok (floorMissing flags.val floor.val)
  ev_floor_unbacked : ∀ snap flags floor,
    RefinesP m.code (m.ev_floor_unbacked snap flags floor) id
      (floorUnbackedAt (bytes snap) flags.val floor.val)
  ev_band_unsupported : ∀ flags, m.ev_band_unsupported flags = ok (bandUnsupported flags.val)
  ev_support_bad : ∀ flags start fin now,
    m.ev_support_bad flags start fin now =
      ok (supportBad flags.val start.val fin.val now.val)
  ev_span_unsupported : ∀ flags start fin,
    m.ev_span_unsupported flags start fin = ok (spanUnsupported flags.val start.val fin.val)
  ev_band_above : ∀ ev flags maxConf,
    Interface.Refines m.code (m.ev_band_above ev flags maxConf) id
      (bandAboveAt (bytes ev) flags.val maxConf.val)
  sm_converter_point : ∀ s converter,
    RefinesB (m.sm_converter_point s converter) (converterPointAt (bytes s) converter)
  sm_floor_differs : ∀ s ev converter,
    RefinesP m.code (m.sm_floor_differs s ev converter) id
      (floorDiffersAt (bytes s) (bytes ev) converter)
  sm_sampled_differs : ∀ s ev converter,
    RefinesB (m.sm_sampled_differs s ev converter) (sampledDiffersAt (bytes s) (bytes ev) converter)

end Interface.EvidenceHelpers
