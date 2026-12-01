/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic

/-! # The joint observation of `typed_observation`, all fields

Interface of `typed_observation` (`programs/engine/src/oracle/route.rs`, line 179), at the
program commit 88c321dd. `Interface/RouteRest.lean` states 14 of the 23 fields of the returned
`JointObservationVNext`; `Refines` here states all 23. The ordinary and collateral observations
and the joint observation are abstract, read through the fields the statement names.

Nothing here is extracted. The statement does not establish anything about the callers of
`typed_observation`, nor about what the fields mean downstream.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RouteTyped

/-- The 23 fields of `JointObservationVNext` (`state/accounts.rs`), in the Rust order. -/
structure Joint where
  /-- `joint_observation_hash`. -/
  jointObservationHash : Array Std.U8 32#usize
  /-- `ordinary_config_revision`. -/
  ordinaryConfigRevision : Std.U64
  /-- `ordinary_snapshot_revision`. -/
  ordinarySnapshotRevision : Std.U64
  /-- `ordinary_twap_revision`. -/
  ordinaryTwapRevision : Std.U64
  /-- `ordinary_observation_slot`. -/
  ordinaryObservationSlot : Std.U64
  /-- `ordinary_valid_until_slot`. -/
  ordinaryValidUntilSlot : Std.U64
  /-- `ordinary_publish_time`. -/
  ordinaryPublishTime : Std.I64
  /-- `ordinary_point_price`. -/
  ordinaryPointPrice : Std.U64
  /-- `collateral_revision`. -/
  collateralRevision : Std.U64
  /-- `collateral_input0_snapshot_revision`. -/
  collateralInput0SnapshotRevision : Std.U64
  /-- `collateral_input1_snapshot_revision`. -/
  collateralInput1SnapshotRevision : Std.U64
  /-- `collateral_observation_slot0`. -/
  collateralObservationSlot0 : Std.U64
  /-- `collateral_observation_slot1`. -/
  collateralObservationSlot1 : Std.U64
  /-- `collateral_valid_until_slot`. -/
  collateralValidUntilSlot : Std.U64
  /-- `collateral_p_lo_q64`. -/
  collateralPLoQ64 : Std.U128
  /-- `collateral_p_hi_q64`. -/
  collateralPHiQ64 : Std.U128
  /-- `normalized_cap_quote_e6`. -/
  normalizedCapQuoteE6 : Std.U64
  /-- `represented_funding_revision`. -/
  representedFundingRevision : Std.U64
  /-- `acceptance_slot`. -/
  acceptanceSlot : Std.U64
  /-- `joint_valid_until_slot`. -/
  jointValidUntilSlot : Std.U64
  /-- `collateral_materialization_slot`. -/
  collateralMaterializationSlot : Std.U64
  /-- `accepted_feed_oi_revision`. -/
  acceptedFeedOiRevision : Std.U64
  /-- `via_ordered_input_hash`. -/
  viaOrderedInputHash : Array Std.U8 32#usize

/-- The extraction of `typed_observation` with the fields it reads: `O` the ordinary
    observation (`oracle::route::OrdinaryObservation`, seven fields read), `C` the collateral
    observation (`oracle::route::CollateralObservation`, five fields read), `J` the joint
    observation, read whole through `joint`. -/
structure Model where
  O : Type
  C : Type
  J : Type
  oConfigRevision : O → Std.U64
  oSnapshotRevision : O → Std.U64
  oTwapRevision : O → Std.U64
  oSlot : O → Std.U64
  oValidUntil : O → Std.U64
  oPublishTime : O → Std.I64
  oPointPrice : O → Std.U64
  cRevision : C → Std.U64
  cValidUntil : C → Std.U64
  cLower : C → Std.U128
  cUpper : C → Std.U128
  cCap : C → Std.U64
  joint : J → Joint
  typed_observation : Array Std.U8 32#usize → O → C → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Result J

/-- The joint observation `typed_observation h o c fr acc jv frev` returns: the hash `h`, the
    seven ordinary fields of `o`, the revision, validity end, bounds and cap of `c`, `fr`,
    `acc`, `jv` and `frev` as the funding revision, acceptance slot, joint validity end and
    FeedOI revision, and zero for the two input revisions, the two input slots, the
    materialization slot and every byte of the ordered-input hash. -/
def expected (m : Model) (h : Array Std.U8 32#usize) (o : m.O) (c : m.C)
    (fr acc jv frev : Std.U64) : Joint where
  jointObservationHash := h
  ordinaryConfigRevision := m.oConfigRevision o
  ordinarySnapshotRevision := m.oSnapshotRevision o
  ordinaryTwapRevision := m.oTwapRevision o
  ordinaryObservationSlot := m.oSlot o
  ordinaryValidUntilSlot := m.oValidUntil o
  ordinaryPublishTime := m.oPublishTime o
  ordinaryPointPrice := m.oPointPrice o
  collateralRevision := m.cRevision c
  collateralInput0SnapshotRevision := 0#u64
  collateralInput1SnapshotRevision := 0#u64
  collateralObservationSlot0 := 0#u64
  collateralObservationSlot1 := 0#u64
  collateralValidUntilSlot := m.cValidUntil c
  collateralPLoQ64 := m.cLower c
  collateralPHiQ64 := m.cUpper c
  normalizedCapQuoteE6 := m.cCap c
  representedFundingRevision := fr
  acceptanceSlot := acc
  jointValidUntilSlot := jv
  collateralMaterializationSlot := 0#u64
  acceptedFeedOiRevision := frev
  viaOrderedInputHash := Array.repeat 32#usize 0#u8

/-- On every input `typed_observation` returns (no panic, no failed arithmetic check), and the
    joint observation it returns reads as `expected` in all 23 fields. -/
structure Refines (m : Model) : Prop where
  typed_observation : ∀ h o c fr acc jv frev, ∃ j,
    m.typed_observation h o c fr acc jv frev = ok j ∧ m.joint j = expected m h o c fr acc jv frev

end Interface.RouteTyped
