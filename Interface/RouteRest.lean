/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.RouteRestM

/-!
# Interface of the extraction of `oracle::route`

Interface of the extraction of `oracle::route` (route.rs:94-332), programs/engine at commit
8f7606dd: `invalid` (`oracle/route.rs:94`), `typed_observation` (`oracle/route.rs:179`),
`OrdinaryLegObservation::has_temporal_floor` (`oracle/route.rs:237`), `leg_support`
(`oracle/route.rs:249`), `finish_route_collateral` (`oracle/route.rs:259`), `sampled_floor_usdc`
(`oracle/route.rs:274`), `finish_sampled_collateral` (`oracle/route.rs:285`),
`sampled_shared_cap` (`oracle/route.rs:311`), `clamp_sampled_via` (`oracle/route.rs:316`),
`OracleSample::has_temporal_floor` (`state/matcher.rs:54`), `live_point_cap`
(`oracle/caps.rs:33`) and `sampled_caps` (`oracle/caps.rs:39`), stated against
`Spec/RouteRestM.lean`. The observations, the leg, the samples and the joint observation are
abstract, read through the fields the statements name. `caps::overlap` and
`caps::sampled_floor_usdc` were kept opaque at extraction: the model carries them as functions,
and the statements hold whatever they return.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RouteRest
open RealSpec.RouteRestM (sampledCaps livePointCap lowerCap)

/-- A floor is temporal when it is sampled and not economic. -/
def temporal (sampled : Option Std.U128) (economic : Bool) : Bool := sampled.isSome && !economic

/-- `support == caps::POINT`: the support is `(u32::MAX, u32::MAX)`. -/
def isPoint (s : Option (Std.U32 × Std.U32)) : Bool :=
  decide (s = some (core.num.U32.MAX, core.num.U32.MAX))

/-- The extracted functions and the readers of their arguments and answers. `O` is an ordinary
    observation; `C` a collateral observation, read as its low and high bounds, cap and revision;
    `J` a joint observation, read as its hash, the same four collateral fields, its two input
    snapshot revisions, its two input slots, its materialization slot, its represented funding
    revision, its acceptance slot, its validity end and its FeedOI revision; `L` an ordinary leg,
    read as its sampled floor, economic flag and support; `S` an oracle sample, read as its
    sampled floor, economic flag, support, raw robust cap, robust cap and degraded flag; `K` a
    matcher collateral observation, read as its cap. `idC` and `idK` read every field of a
    collateral observation but its cap. `E` is the error type, read as a code (`Custom(n)` as `n`,
    `InvalidAccountData` as `2^32 + 2`). `floorUsdc` and `overlap` are the two opaque `caps`
    functions (`overlap` on a pair of legs). -/
structure Model where
  E : Type
  code : E → Nat
  O : Type
  C : Type
  J : Type
  L : Type
  S : Type
  K : Type
  IdC : Type
  IdK : Type
  cLo : C → Std.U128
  cHi : C → Std.U128
  cCap : C → Std.U64
  cRev : C → Std.U64
  idC : C → IdC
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
  sampleSupport : S → Option (Std.U32 × Std.U32)
  sampleRawCap : S → Std.U128
  sampleRobustCap : S → Std.U128
  sampleDegraded : S → Std.U8
  kCap : K → Std.U64
  idK : K → IdK
  floorUsdc : Std.U128 → Std.U128 → Std.U8 → Result (core.result.Result Std.U128 E)
  overlap : Option (Std.U32 × Std.U32) × Bool → Option (Std.U32 × Std.U32) × Bool →
    Result (core.result.Result (Option (Std.U32 × Std.U32)) E)
  invalid : Result E
  typed_observation : Array Std.U8 32#usize → O → C → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Result J
  leg_has_temporal_floor : L → Result Bool
  leg_support : L → Result (Option (Std.U32 × Std.U32) × Bool)
  sample_has_temporal_floor : S → Result Bool
  live_point_cap : Std.U128 → Result Std.U128
  sampled_caps : Std.U128 → Result (Std.U128 × Std.U128)
  sampled_floor_usdc : S → Option Std.U128 → Result (core.result.Result (Option Std.U128) E)
  sampled_shared_cap : S → Option Std.U128 → Result (core.result.Result (Option Std.U128) E)
  clamp_sampled_via : S → Std.U128 → Bool → K → Result (core.result.Result K E)
  finish_route_collateral : C → Std.U128 → Bool → Option (Std.U32 × Std.U32) × Bool →
    Option (Std.U32 × Std.U32) × Bool → Result (core.result.Result Unit E × C)
  finish_sampled_collateral : K → S → S → Option S → Option (Std.U32 × Std.U32) × Bool → Bool →
    Result (core.result.Result Unit E × K)

/-- The temporal test of a sample. -/
def Model.sampleTemporal (m : Model) (s : m.S) : Bool :=
  temporal (m.sampleFloor s) (m.sampleEconomic s)

/-- `converter_sample.is_some_and(|c| c.has_temporal_floor())`. -/
def Model.convTemporal (m : Model) (conv : Option m.S) : Bool := conv.any m.sampleTemporal

/-- `converter_sample.is_some_and(|c| c.sampled_floor.is_some())`. -/
def Model.convFloor (m : Model) (conv : Option m.S) : Bool :=
  conv.any (fun c => (m.sampleFloor c).isSome)

/-- `ordinary_sampled` (route.rs:293-294). -/
def Model.ordSampled (m : Model) (raw : m.S) (conv : Option m.S) : Bool :=
  (m.sampleTemporal raw && !isPoint (m.sampleSupport raw)) || m.convTemporal conv

/-- `k'` is `k` with its cap lowered to `x` (`cap.min(u64::try_from(x).unwrap_or(u64::MAX))`): its
    cap reads `lowerCap` of the cap of `k` and `x`, and its other fields are those of `k`. -/
def Model.Lowered (m : Model) (k k' : m.K) (x : Nat) : Prop :=
  (m.kCap k').val = lowerCap (m.kCap k).val x ∧ m.idK k' = m.idK k

/-- The same for a route collateral observation. -/
def Model.LoweredC (m : Model) (c c' : m.C) (x : Nat) : Prop :=
  (m.cCap c').val = lowerCap (m.cCap c).val x ∧ m.idC c' = m.idC c

/-- `overlap` passes: the ordinary sample `o` is degraded (`overlap` is not called), or `overlap`
    returns `Ok` on the ordinary leg and the collateral leg `cs`. -/
def Model.OverlapPasses (m : Model) (o raw : m.S) (conv : Option m.S)
    (cs : Option (Std.U32 × Std.U32) × Bool) : Prop :=
  m.sampleDegraded o ≠ 0#u8 ∨ ∃ v, m.overlap (m.sampleSupport o, m.ordSampled raw conv) cs =
      ok (.Ok v)

/-- On every input each function returns (no panic, no failed arithmetic check).
    `typed_observation h o c fr acc jv frev` keeps the hash `h` and the collateral bounds, cap and
    revision of `c`, zeroes the input snapshot revisions, the input slots and the materialization
    slot, and takes `fr`, `acc`, `jv` and `frev` as its represented funding revision, acceptance
    slot, validity end and FeedOI revision (the ordinary fields are not stated). The two
    `has_temporal_floor` answer `temporal` of the sampled floor and the economic flag, and
    `leg_support` the leg's support with that answer. The cap helpers answer `livePointCap` and
    `sampledCaps` of their argument. `invalid` is `InvalidAccountData`.

    `sampled_floor_usdc` answers no floor for a sample without one, the sample's floor without a
    converter, and otherwise the answer of `caps::sampled_floor_usdc` on the floor, the converter's
    low price and 9 decimals. `sampled_shared_cap` passes a refusal through and maps the floor to
    its shared FeedOI cap. `clamp_sampled_via` passes a refusal through, keeps the observation
    without a floor, and otherwise lowers its cap: to the position cap of the floor (not dual), to
    the live point cap of the floor (dual, `POINT` support), or to the smaller of the live point cap
    and the converted raw robust cap (dual, sampled support), whose refusal passes through.
    `finish_route_collateral` returns the refusal of `overlap` with the observation unchanged, and
    otherwise lowers the cap to the ordinary cap when `clamp`, nothing else changing.
    `finish_sampled_collateral` returns the refusal of `overlap` for a sample that is not degraded;
    when `overlap` passes, a funded market refuses a converter with a temporal floor (`Custom(50)`),
    and otherwise the cap is lowered to the ordinary robust cap when the ordinary sample or the
    converter carries a sampled floor; the observation is unchanged on a refusal. -/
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
  invalid : ∃ e, m.invalid = ok e ∧ m.code e = 2 ^ 32 + 2
  sampled_floor_none : ∀ s cl, m.sampleFloor s = none → m.sampled_floor_usdc s cl = ok (.Ok none)
  sampled_floor_unconverted : ∀ s f, m.sampleFloor s = some f →
    m.sampled_floor_usdc s none = ok (.Ok (some f))
  sampled_floor_converted : ∀ s f l v, m.sampleFloor s = some f →
      m.floorUsdc f l 9#u8 = ok (.Ok v) →
    m.sampled_floor_usdc s (some l) = ok (.Ok (some v))
  sampled_floor_refused : ∀ s f l e, m.sampleFloor s = some f → m.floorUsdc f l 9#u8 = ok (.Err e) →
    m.sampled_floor_usdc s (some l) = ok (.Err e)
  shared_cap_refused : ∀ s cl e, m.sampled_floor_usdc s cl = ok (.Err e) →
    m.sampled_shared_cap s cl = ok (.Err e)
  shared_cap : ∀ s cl o, m.sampled_floor_usdc s cl = ok (.Ok o) →
    ∃ o', m.sampled_shared_cap s cl = ok (.Ok o') ∧
      o'.map (·.val) = o.map (fun f => (sampledCaps f.val).2)
  clamp_refused : ∀ s lower dual k e, m.sampled_floor_usdc s (some lower) = ok (.Err e) →
    m.clamp_sampled_via s lower dual k = ok (.Err e)
  clamp_none : ∀ s lower dual k, m.sampled_floor_usdc s (some lower) = ok (.Ok none) →
    m.clamp_sampled_via s lower dual k = ok (.Ok k)
  clamp_single : ∀ s lower k fl, m.sampled_floor_usdc s (some lower) = ok (.Ok (some fl)) →
    ∃ k', m.clamp_sampled_via s lower false k = ok (.Ok k') ∧ m.Lowered k k' (sampledCaps fl.val).1
  clamp_dual_point : ∀ s lower k fl, m.sampled_floor_usdc s (some lower) = ok (.Ok (some fl)) →
    isPoint (m.sampleSupport s) = true →
    ∃ k', m.clamp_sampled_via s lower true k = ok (.Ok k') ∧ m.Lowered k k' (livePointCap fl.val)
  clamp_dual_refused : ∀ s lower k fl e, m.sampled_floor_usdc s (some lower) = ok (.Ok (some fl)) →
    isPoint (m.sampleSupport s) = false → m.floorUsdc (m.sampleRawCap s) lower 9#u8 = ok (.Err e) →
    m.clamp_sampled_via s lower true k = ok (.Err e)
  clamp_dual : ∀ s lower k fl v, m.sampled_floor_usdc s (some lower) = ok (.Ok (some fl)) →
    isPoint (m.sampleSupport s) = false → m.floorUsdc (m.sampleRawCap s) lower 9#u8 = ok (.Ok v) →
    ∃ k', m.clamp_sampled_via s lower true k = ok (.Ok k') ∧
      m.Lowered k k' (min (livePointCap fl.val) v.val)
  finish_route_refused : ∀ c oc clamp ps cs e, m.overlap ps cs = ok (.Err e) →
    m.finish_route_collateral c oc clamp ps cs = ok (.Err e, c)
  finish_route_kept : ∀ c oc ps cs v, m.overlap ps cs = ok (.Ok v) →
    m.finish_route_collateral c oc false ps cs = ok (.Ok (), c)
  finish_route_lowered : ∀ c oc ps cs v, m.overlap ps cs = ok (.Ok v) →
    ∃ c', m.finish_route_collateral c oc true ps cs = ok (.Ok (), c') ∧ m.LoweredC c c' oc.val
  finish_sampled_refused : ∀ k o raw conv cs funded e, m.sampleDegraded o = 0#u8 →
    m.overlap (m.sampleSupport o, m.ordSampled raw conv) cs = ok (.Err e) →
    m.finish_sampled_collateral k o raw conv cs funded = ok (.Err e, k)
  finish_sampled_binding : ∀ k o raw conv cs, m.convTemporal conv = true →
    m.OverlapPasses o raw conv cs →
    ∃ e, m.finish_sampled_collateral k o raw conv cs true = ok (.Err e, k) ∧ m.code e = 50
  finish_sampled_kept : ∀ k o raw conv cs funded, (funded && m.convTemporal conv) = false →
    m.OverlapPasses o raw conv cs → ((m.sampleFloor o).isSome || m.convFloor conv) = false →
    m.finish_sampled_collateral k o raw conv cs funded = ok (.Ok (), k)
  finish_sampled_lowered : ∀ k o raw conv cs funded, (funded && m.convTemporal conv) = false →
    m.OverlapPasses o raw conv cs → ((m.sampleFloor o).isSome || m.convFloor conv) = true →
    ∃ k', m.finish_sampled_collateral k o raw conv cs funded = ok (.Ok (), k') ∧
      m.Lowered k k' (m.sampleRobustCap o).val

end Interface.RouteRest
