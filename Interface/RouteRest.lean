/-
  Interface of six extracted functions of `oracle::route` and `oracle::caps`, programs/engine at
  commit 8f7606dd: `typed_observation` (`oracle/route.rs:179`),
  `OrdinaryLegObservation::has_temporal_floor` (`oracle/route.rs:237`), `leg_support`
  (`oracle/route.rs:249`), `OracleSample::has_temporal_floor` (`state/matcher.rs:54`),
  `live_point_cap` (`oracle/caps.rs:33`) and `sampled_caps` (`oracle/caps.rs:39`), the two caps
  stated against `Spec/RouteRestM.lean`. The observations, the leg, the sample and the joint
  observation are abstract, read through the fields the statements name.
-/
module
public import Interface.Basic
public import Spec.RouteRestM
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RouteRest
open RealSpec.RouteRestM (sampledCaps livePointCap)

/-- A floor is temporal when it is sampled and not economic. -/
def temporal (sampled : Option Std.U128) (economic : Bool) : Bool := sampled.isSome && !economic

/-- The extracted functions and the readers of their arguments and answers. `O` is an ordinary
    observation; `C` a collateral observation, read as its low and high bounds, cap and revision;
    `J` a joint observation, read as its hash, the same four collateral fields, its two input
    snapshot revisions, its two input slots, its materialization slot, its represented funding
    revision, its acceptance slot, its validity end and its FeedOI revision; `L` an ordinary leg,
    read as its sampled floor, economic flag and support; `S` an oracle sample, read as its
    sampled floor and economic flag. -/
structure Model where
  O : Type
  C : Type
  J : Type
  L : Type
  S : Type
  cLo : C → Std.U128
  cHi : C → Std.U128
  cCap : C → Std.U64
  cRev : C → Std.U64
  jHash : J → Array Std.U8 32#usize
  jLo : J → Std.U128
  jHi : J → Std.U128
  jCap : J → Std.U64
  jRev : J → Std.U64
  jInputRevisions : J → Std.U64 × Std.U64
  jInputSlots : J → Std.U64 × Std.U64
  jMaterialization : J → Std.U64
  jFunding : J → Std.U64
  jAcceptance : J → Std.U64
  jValidUntil : J → Std.U64
  jFeedOi : J → Std.U64
  legFloor : L → Option Std.U128
  legEconomic : L → Bool
  legSupport : L → Option (Std.U32 × Std.U32)
  sampleFloor : S → Option Std.U128
  sampleEconomic : S → Bool
  typed_observation : Array Std.U8 32#usize → O → C → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Result J
  leg_has_temporal_floor : L → Result Bool
  leg_support : L → Result (Option (Std.U32 × Std.U32) × Bool)
  sample_has_temporal_floor : S → Result Bool
  live_point_cap : Std.U128 → Result Std.U128
  sampled_caps : Std.U128 → Result (Std.U128 × Std.U128)

/-- On every input each function returns (no panic, no failed arithmetic check).
    `typed_observation h o c fr acc jv frev` keeps the hash `h` and the collateral bounds, cap and
    revision of `c`, zeroes the input snapshot revisions, the input slots and the materialization
    slot, and takes `fr`, `acc`, `jv` and `frev` as its represented funding revision, acceptance
    slot, validity end and FeedOI revision (the ordinary fields are not stated). The two
    `has_temporal_floor` answer `temporal` of the sampled floor and the economic flag, and
    `leg_support` the leg's support with that answer. The cap helpers answer `livePointCap` and
    `sampledCaps` of their argument. -/
structure Refines (m : Model) : Prop where
  typed_observation : ∀ h o c fr acc jv frev, ∃ j, m.typed_observation h o c fr acc jv frev = ok j ∧
    m.jHash j = h ∧ m.jLo j = m.cLo c ∧ m.jHi j = m.cHi c ∧ m.jCap j = m.cCap c ∧
    m.jRev j = m.cRev c ∧ m.jInputRevisions j = (0#u64, 0#u64) ∧
    m.jInputSlots j = (0#u64, 0#u64) ∧ m.jMaterialization j = 0#u64 ∧ m.jFunding j = fr ∧
    m.jAcceptance j = acc ∧ m.jValidUntil j = jv ∧ m.jFeedOi j = frev
  leg_has_temporal_floor : ∀ l,
    m.leg_has_temporal_floor l = ok (temporal (m.legFloor l) (m.legEconomic l))
  leg_support : ∀ l,
    m.leg_support l = ok (m.legSupport l, temporal (m.legFloor l) (m.legEconomic l))
  sample_has_temporal_floor : ∀ s,
    m.sample_has_temporal_floor s = ok (temporal (m.sampleFloor s) (m.sampleEconomic s))
  live_point_cap : ∀ d, ∃ z, m.live_point_cap d = ok z ∧ z.val = livePointCap d.val
  sampled_caps : ∀ f, ∃ a b, m.sampled_caps f = ok (a, b) ∧ (a.val, b.val) = sampledCaps f.val

end Interface.RouteRest
