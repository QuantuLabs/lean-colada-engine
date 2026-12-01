/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RouteRestCaps
public import Headline.RouteRest

/-!
# Headline theorems on the sampled collateral path of `oracle::route` with its two `caps` callees

Headline theorems on the sampled collateral path of `oracle::route` with its two `caps` callees
(programs/engine, engine tree d8a4d29f), from `Interface.RouteRestCaps`: what
`sampled_floor_usdc`, `sampled_shared_cap`, `clamp_sampled_via`, `finish_route_collateral` and
`finish_sampled_collateral` return, read through `Spec/RouteRestCapsM.lean` and
`Spec/RouteRestM.lean`. A conversion of a floor, and a common support of the legs, that the
specification refuses give `InvalidAccountData`; the statements of `Headline/RouteRest.lean`
that assumed the callees return hold with no such hypothesis.

The theorems take the `Refines` statements of `Interface.RouteRestCaps` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.RouteRestCaps
open Interface.RouteRestCaps Spec.RouteRestCapsM RealSpec.RouteRestM

variable {m : Interface.RouteRest.Model}

theorem nine : (9#u8 : Std.U8).val = 9 := by first | rfl | decide | simp

/-! ## The two callees -/

/-- A conversion that the specification accepts returns `Ok` of its value. -/
theorem floor_ok (h : Interface.RouteRestCaps.Refines m) {f l : Std.U128} {d : Std.U8} {v : Nat}
    (hs : sampledFloorUsdc f.val l.val d.val = some v) :
    ∃ w, m.floorUsdc f l d = ok (.Ok w) ∧ w.val = v := by
  obtain ⟨r, hr, hrs⟩ := h.floorUsdc f l d
  rw [hs] at hrs
  cases r with
  | Ok w =>
    refine ⟨w, hr, ?_⟩
    simp only [Interface.readR, orBad, Except.ok.injEq] at hrs
    exact hrs
  | Err e => simp [Interface.readR, orBad] at hrs

/-- A conversion that the specification refuses returns `InvalidAccountData`. -/
theorem floor_bad (h : Interface.RouteRestCaps.Refines m) {f l : Std.U128} {d : Std.U8}
    (hs : sampledFloorUsdc f.val l.val d.val = none) :
    ∃ e, m.floorUsdc f l d = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨r, hr, hrs⟩ := h.floorUsdc f l d
  rw [hs] at hrs
  cases r with
  | Ok w => simp [Interface.readR, orBad] at hrs
  | Err e =>
    refine ⟨e, hr, ?_⟩
    simp only [Interface.readR, orBad, Except.error.injEq] at hrs
    exact hrs

/-- A common support that the specification accepts is returned as `Ok`. -/
theorem overlap_ok (h : Interface.RouteRestCaps.Refines m) {a b : Option (Std.U32 × Std.U32) × Bool}
    {c : Support} (hs : overlap [leg a, leg b] = some c) :
    ∃ v, m.overlap a b = ok (.Ok v) ∧ supp v = c := by
  obtain ⟨r, hr, hrs⟩ := h.overlap a b
  rw [hs] at hrs
  cases r with
  | Ok v =>
    refine ⟨v, hr, ?_⟩
    simp only [Interface.readR, orBad, Except.ok.injEq] at hrs
    exact hrs
  | Err e => simp [Interface.readR, orBad] at hrs

/-- A common support that the specification refuses returns `InvalidAccountData`. -/
theorem overlap_bad (h : Interface.RouteRestCaps.Refines m)
    {a b : Option (Std.U32 × Std.U32) × Bool} (hs : overlap [leg a, leg b] = none) :
    ∃ e, m.overlap a b = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨r, hr, hrs⟩ := h.overlap a b
  rw [hs] at hrs
  cases r with
  | Ok v => simp [Interface.readR, orBad] at hrs
  | Err e =>
    refine ⟨e, hr, ?_⟩
    simp only [Interface.readR, orBad, Except.error.injEq] at hrs
    exact hrs

/-- `caps::sampled_floor_usdc` always returns. -/
theorem floor_returns (h : Interface.RouteRestCaps.Refines m) (f l : Std.U128) (d : Std.U8) :
    ∃ r, m.floorUsdc f l d = ok r := by
  obtain ⟨r, hr, -⟩ := h.floorUsdc f l d
  exact ⟨r, hr⟩

/-- `caps::overlap` always returns. -/
theorem overlap_returns (h : Interface.RouteRestCaps.Refines m)
    (a b : Option (Std.U32 × Std.U32) × Bool) : ∃ r, m.overlap a b = ok r := by
  obtain ⟨r, hr, -⟩ := h.overlap a b
  exact ⟨r, hr⟩

/-! ## The sampled floor and the shared cap -/

/-- `sampled_floor_usdc` of `oracle::route` returns, on every input, `routeFloor` of the sample's
    floor and the converter's low price: no floor, the floor, or the floor converted with 9
    decimals; `InvalidAccountData` when that conversion refuses. -/
theorem sampled_floor (h : Interface.RouteRestCaps.Refines m) (s : m.S) (cl : Option Std.U128) :
    Interface.Refines m.code (m.sampled_floor_usdc s cl) (Option.map (·.val))
      (orBad (routeFloor ((m.sampleFloor s).map (·.val)) (cl.map (·.val)))) := by
  cases hf : m.sampleFloor s with
  | none => exact ⟨_, h.rest.sampled_floor_none s cl hf, rfl⟩
  | some f =>
    cases cl with
    | none => exact ⟨_, h.rest.sampled_floor_unconverted s f hf, rfl⟩
    | some l =>
      cases hc : sampledFloorUsdc f.val l.val 9 with
      | none =>
        obtain ⟨e, he, hcode⟩ := floor_bad h (d := 9#u8) (by rw [nine]; exact hc)
        refine ⟨_, h.rest.sampled_floor_refused s f l e hf he, ?_⟩
        simp [Interface.readR, routeFloor, hc, orBad, hcode]
      | some v =>
        obtain ⟨w, hw, hwv⟩ := floor_ok h (d := 9#u8) (by rw [nine]; exact hc)
        refine ⟨_, h.rest.sampled_floor_converted s f l w hf hw, ?_⟩
        simp [Interface.readR, routeFloor, hc, orBad, hwv]

/-- `sampled_shared_cap` returns, on every input, the shared FeedOI cap (`sampledCaps`, second
    component) of the floor `routeFloor` gives, no cap without a floor, and `InvalidAccountData`
    when the conversion refuses. -/
theorem shared_cap (h : Interface.RouteRestCaps.Refines m) (s : m.S) (cl : Option Std.U128) :
    Interface.Refines m.code (m.sampled_shared_cap s cl) (Option.map (·.val))
      (orBad ((routeFloor ((m.sampleFloor s).map (·.val)) (cl.map (·.val))).map
        (Option.map (fun f => (sampledCaps f).2)))) := by
  obtain ⟨r, hr, hrs⟩ := sampled_floor h s cl
  cases hrf : routeFloor ((m.sampleFloor s).map (·.val)) (cl.map (·.val)) with
  | none =>
    rw [hrf] at hrs
    cases r with
    | Ok o => simp [Interface.readR, orBad] at hrs
    | Err e =>
      refine ⟨_, h.rest.shared_cap_refused s cl e hr, ?_⟩
      simp only [Interface.readR, orBad, Except.error.injEq] at hrs
      simp [Interface.readR, orBad, hrs]
  | some x =>
    rw [hrf] at hrs
    cases r with
    | Err e => simp [Interface.readR, orBad] at hrs
    | Ok o =>
      obtain ⟨o', ho', hmap⟩ := h.rest.shared_cap s cl o hr
      refine ⟨_, ho', ?_⟩
      simp only [Interface.readR, orBad, Except.ok.injEq] at hrs
      simp only [Interface.readR, orBad, Option.map_some, Except.ok.injEq]
      rw [hmap, ← hrs, Option.map_map]
      rfl

/-! ## The clamp of a matcher collateral observation -/

/-- With a sample that has a floor, `clamp_sampled_via` refuses with `InvalidAccountData` when the
    conversion of the floor at the converter's low price refuses. -/
theorem clamp_refused (h : Interface.RouteRestCaps.Refines m) {s : m.S} {f lower : Std.U128}
    (dual : Bool) (k : m.K) (hf : m.sampleFloor s = some f)
    (hc : sampledFloorUsdc f.val lower.val 9 = none) :
    ∃ e, m.clamp_sampled_via s lower dual k = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨e, he, hcode⟩ := floor_bad h (d := 9#u8) (by rw [nine]; exact hc)
  exact ⟨e, h.rest.clamp_refused s lower dual k e (h.rest.sampled_floor_refused s f lower e hf he),
    hcode⟩

/-- A sample without a floor leaves the observation as it is. -/
theorem clamp_none (h : Interface.RouteRestCaps.Refines m) {s : m.S} (lower : Std.U128)
    (dual : Bool) (k : m.K) (hf : m.sampleFloor s = none) :
    m.clamp_sampled_via s lower dual k = ok (.Ok k) :=
  h.rest.clamp_none s lower dual k (h.rest.sampled_floor_none s (some lower) hf)

/-- Not dual: the cap is lowered to the position cap (`sampledCaps`, first component) of the
    converted floor. -/
theorem clamp_single (h : Interface.RouteRestCaps.Refines m) {s : m.S} {f lower : Std.U128}
    {v : Nat} (k : m.K) (hf : m.sampleFloor s = some f)
    (hc : sampledFloorUsdc f.val lower.val 9 = some v) :
    ∃ k', m.clamp_sampled_via s lower false k = ok (.Ok k') ∧ m.Lowered k k' (sampledCaps v).1 := by
  obtain ⟨w, hw, hwv⟩ := floor_ok h (d := 9#u8) (by rw [nine]; exact hc)
  have := h.rest.clamp_single s lower k w (h.rest.sampled_floor_converted s f lower w hf hw)
  rw [hwv] at this
  exact this

/-- Dual with a `POINT` support: the cap is lowered to the live point cap of the converted
    floor. -/
theorem clamp_dual_point (h : Interface.RouteRestCaps.Refines m) {s : m.S} {f lower : Std.U128}
    {v : Nat} (k : m.K) (hf : m.sampleFloor s = some f)
    (hc : sampledFloorUsdc f.val lower.val 9 = some v)
    (hp : Interface.RouteRest.isPoint (m.sampleSupport s) = true) :
    ∃ k', m.clamp_sampled_via s lower true k = ok (.Ok k') ∧ m.Lowered k k' (livePointCap v) := by
  obtain ⟨w, hw, hwv⟩ := floor_ok h (d := 9#u8) (by rw [nine]; exact hc)
  have := h.rest.clamp_dual_point s lower k w (h.rest.sampled_floor_converted s f lower w hf hw) hp
  rw [hwv] at this
  exact this

/-- Dual with a sampled support: refused with `InvalidAccountData` when the conversion of the raw
    robust cap at the converter's low price refuses. -/
theorem clamp_dual_refused (h : Interface.RouteRestCaps.Refines m) {s : m.S} {f lower : Std.U128}
    {v : Nat} (k : m.K) (hf : m.sampleFloor s = some f)
    (hc : sampledFloorUsdc f.val lower.val 9 = some v)
    (hp : Interface.RouteRest.isPoint (m.sampleSupport s) = false)
    (hr : sampledFloorUsdc (m.sampleRawCap s).val lower.val 9 = none) :
    ∃ e, m.clamp_sampled_via s lower true k = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨w, hw, -⟩ := floor_ok h (d := 9#u8) (by rw [nine]; exact hc)
  obtain ⟨e, he, hcode⟩ := floor_bad h (d := 9#u8) (by rw [nine]; exact hr)
  exact ⟨e, h.rest.clamp_dual_refused s lower k w e
    (h.rest.sampled_floor_converted s f lower w hf hw) hp he, hcode⟩

/-- Dual with a sampled support: the cap is lowered to the smaller of the live point cap of the
    converted floor and the converted raw robust cap. -/
theorem clamp_dual (h : Interface.RouteRestCaps.Refines m) {s : m.S} {f lower : Std.U128}
    {v u : Nat} (k : m.K) (hf : m.sampleFloor s = some f)
    (hc : sampledFloorUsdc f.val lower.val 9 = some v)
    (hp : Interface.RouteRest.isPoint (m.sampleSupport s) = false)
    (hr : sampledFloorUsdc (m.sampleRawCap s).val lower.val 9 = some u) :
    ∃ k', m.clamp_sampled_via s lower true k = ok (.Ok k') ∧
      m.Lowered k k' (min (livePointCap v) u) := by
  obtain ⟨w, hw, hwv⟩ := floor_ok h (d := 9#u8) (by rw [nine]; exact hc)
  obtain ⟨x, hx, hxv⟩ := floor_ok h (d := 9#u8) (by rw [nine]; exact hr)
  have := h.rest.clamp_dual s lower k w x (h.rest.sampled_floor_converted s f lower w hf hw) hp hx
  rw [hwv, hxv] at this
  exact this

/-- A matcher collateral observation that `clamp_sampled_via` returns has a cap at most that of
    the observation it was given. -/
theorem clamp_never_raises (h : Interface.RouteRestCaps.Refines m) {s : m.S} {lower : Std.U128}
    {dual : Bool} {k k' : m.K} (hc : m.clamp_sampled_via s lower dual k = ok (.Ok k')) :
    (m.kCap k').val ≤ (m.kCap k).val :=
  Headline.RouteRest.clamp_never_raises h.rest (floor_returns h) hc

/-! ## The two finishing steps -/

/-- `finish_route_collateral` refuses with `InvalidAccountData`, the observation unchanged, when
    the specification refuses the common support of the two legs. -/
theorem finish_route_refused (h : Interface.RouteRestCaps.Refines m) (c : m.C) (oc : Std.U128)
    (clamp : Bool) {ps cs : Option (Std.U32 × Std.U32) × Bool}
    (hs : overlap [leg ps, leg cs] = none) :
    ∃ e, m.finish_route_collateral c oc clamp ps cs = ok (.Err e, c) ∧
      m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨e, he, hcode⟩ := overlap_bad h hs
  exact ⟨e, h.rest.finish_route_refused c oc clamp ps cs e he, hcode⟩

/-- When the specification accepts the common support, `finish_route_collateral` without the
    clamp returns `Ok` and the observation unchanged. -/
theorem finish_route_kept (h : Interface.RouteRestCaps.Refines m) (c : m.C) (oc : Std.U128)
    {ps cs : Option (Std.U32 × Std.U32) × Bool} {x : Support}
    (hs : overlap [leg ps, leg cs] = some x) :
    m.finish_route_collateral c oc false ps cs = ok (.Ok (), c) := by
  obtain ⟨v, hv, -⟩ := overlap_ok h hs
  exact h.rest.finish_route_kept c oc ps cs v hv

/-- When the specification accepts the common support, `finish_route_collateral` with the clamp
    returns `Ok` and the observation with its cap lowered to the ordinary cap. -/
theorem finish_route_lowered (h : Interface.RouteRestCaps.Refines m) (c : m.C) (oc : Std.U128)
    {ps cs : Option (Std.U32 × Std.U32) × Bool} {x : Support}
    (hs : overlap [leg ps, leg cs] = some x) :
    ∃ c', m.finish_route_collateral c oc true ps cs = ok (.Ok (), c') ∧ m.LoweredC c c' oc.val := by
  obtain ⟨v, hv, -⟩ := overlap_ok h hs
  exact h.rest.finish_route_lowered c oc ps cs v hv

/-- The collateral observation that `finish_route_collateral` returns, with or without a refusal,
    has a cap at most that of the observation it was given. -/
theorem finish_route_never_raises (h : Interface.RouteRestCaps.Refines m) {c c' : m.C}
    {oc : Std.U128} {clamp : Bool} {ps cs : Option (Std.U32 × Std.U32) × Bool}
    {r : core.result.Result Unit m.E}
    (hc : m.finish_route_collateral c oc clamp ps cs = ok (r, c')) :
    (m.cCap c').val ≤ (m.cCap c).val :=
  Headline.RouteRest.finish_route_never_raises h.rest (overlap_returns h ps cs) hc

/-- The degraded test and the common support that `finish_sampled_collateral` needs pass. -/
theorem passes_of (h : Interface.RouteRestCaps.Refines m) {o raw : m.S} {conv : Option m.S}
    {cs : Option (Std.U32 × Std.U32) × Bool}
    (hov : m.sampleDegraded o ≠ 0#u8 ∨ overlap (ordLegs m o raw conv cs) ≠ none) :
    m.OverlapPasses o raw conv cs := by
  rcases hov with hd | hd
  · exact Or.inl hd
  · cases hx : overlap (ordLegs m o raw conv cs) with
    | none => exact absurd hx hd
    | some x =>
      obtain ⟨v, hv, -⟩ := overlap_ok h (a := (m.sampleSupport o,
          m.ordSampled raw conv)) (b := cs) hx
      exact Or.inr ⟨v, hv⟩

/-- `finish_sampled_collateral` on a sample that is not degraded refuses with
    `InvalidAccountData`, the observation unchanged, when the specification refuses the common
    support of the ordinary and collateral legs. -/
theorem finish_sampled_refused (h : Interface.RouteRestCaps.Refines m) (k : m.K) {o raw : m.S}
    {conv : Option m.S} {cs : Option (Std.U32 × Std.U32) × Bool} (funded : Bool)
    (hd : m.sampleDegraded o = 0#u8) (hs : overlap (ordLegs m o raw conv cs) = none) :
    ∃ e, m.finish_sampled_collateral k o raw conv cs funded = ok (.Err e, k) ∧
      m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨e, he, hcode⟩ := overlap_bad h (a := (m.sampleSupport o,
      m.ordSampled raw conv)) (b := cs) hs
  exact ⟨e, h.rest.finish_sampled_refused k o raw conv cs funded e hd he, hcode⟩

/-- When the test passes, a funded market refuses a converter with a temporal floor with
    `Custom(50)`, the observation unchanged. -/
theorem finish_sampled_binding (h : Interface.RouteRestCaps.Refines m) (k : m.K) {o raw : m.S}
    {conv : Option m.S} {cs : Option (Std.U32 × Std.U32) × Bool}
    (hb : m.convTemporal conv = true)
    (hov : m.sampleDegraded o ≠ 0#u8 ∨ overlap (ordLegs m o raw conv cs) ≠ none) :
    ∃ e, m.finish_sampled_collateral k o raw conv cs true = ok (.Err e, k) ∧ m.code e = 50 :=
  h.rest.finish_sampled_binding k o raw conv cs hb (passes_of h hov)

/-- When the test passes and no binding refusal applies, an ordinary sample and a converter
    without a sampled floor leave the observation as it is. -/
theorem finish_sampled_kept (h : Interface.RouteRestCaps.Refines m) (k : m.K) {o raw : m.S}
    {conv : Option m.S} {cs : Option (Std.U32 × Std.U32) × Bool} {funded : Bool}
    (hb : (funded && m.convTemporal conv) = false)
    (hov : m.sampleDegraded o ≠ 0#u8 ∨ overlap (ordLegs m o raw conv cs) ≠ none)
    (hc : ((m.sampleFloor o).isSome || m.convFloor conv) = false) :
    m.finish_sampled_collateral k o raw conv cs funded = ok (.Ok (), k) :=
  h.rest.finish_sampled_kept k o raw conv cs funded hb (passes_of h hov) hc

/-- When the test passes and no binding refusal applies, an ordinary sample or a converter with a
    sampled floor lowers the cap to the ordinary robust cap. -/
theorem finish_sampled_lowered (h : Interface.RouteRestCaps.Refines m) (k : m.K) {o raw : m.S}
    {conv : Option m.S} {cs : Option (Std.U32 × Std.U32) × Bool} {funded : Bool}
    (hb : (funded && m.convTemporal conv) = false)
    (hov : m.sampleDegraded o ≠ 0#u8 ∨ overlap (ordLegs m o raw conv cs) ≠ none)
    (hc : ((m.sampleFloor o).isSome || m.convFloor conv) = true) :
    ∃ k', m.finish_sampled_collateral k o raw conv cs funded = ok (.Ok (), k') ∧
      m.Lowered k k' (m.sampleRobustCap o).val :=
  h.rest.finish_sampled_lowered k o raw conv cs funded hb (passes_of h hov) hc

/-- The matcher collateral observation that `finish_sampled_collateral` returns, with or without
    a refusal, has a cap at most that of the observation it was given. -/
theorem finish_sampled_never_raises (h : Interface.RouteRestCaps.Refines m) {k k' : m.K}
    {o raw : m.S} {conv : Option m.S} {cs : Option (Std.U32 × Std.U32) × Bool} {funded : Bool}
    {r : core.result.Result Unit m.E}
    (hc : m.finish_sampled_collateral k o raw conv cs funded = ok (r, k')) :
    (m.kCap k').val ≤ (m.kCap k).val :=
  Headline.RouteRest.finish_sampled_never_raises h.rest
    (overlap_returns h (m.sampleSupport o, m.ordSampled raw conv) cs) hc

end Headline.RouteRestCaps
