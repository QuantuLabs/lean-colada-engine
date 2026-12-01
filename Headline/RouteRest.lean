/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RouteRest

/-!
# Headline theorems on the sampled collateral path of `oracle::route`

Headline theorems on the sampled collateral path of `oracle::route` (programs/engine at commit
8f7606dd), from `Interface.RouteRest`, for any answers of the two opaque `caps` functions that
return: `clamp_sampled_via`, `finish_route_collateral` and `finish_sampled_collateral` never
raise the cap of the collateral observation they are given.

The theorems take the `Refines` statements of `Interface.RouteRest` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.RouteRest
open Interface.RouteRest RealSpec.RouteRestM

variable {m : Model}

theorem lowered_le {k k' : m.K} {x : Nat} (hl : m.Lowered k k' x) :
    (m.kCap k').val ≤ (m.kCap k).val := by
  obtain ⟨h1, -⟩ := hl
  rw [h1]; exact lowerCap_le _ _

theorem loweredC_le {c c' : m.C} {x : Nat} (hl : m.LoweredC c c' x) :
    (m.cCap c').val ≤ (m.cCap c).val := by
  obtain ⟨h1, -⟩ := hl
  rw [h1]; exact lowerCap_le _ _

/-- When `caps::sampled_floor_usdc` returns, so does the route's `sampled_floor_usdc`. -/
theorem sampled_floor_returns (hm : Refines m) (hf : ∀ f l d, ∃ r, m.floorUsdc f l d = ok r)
    (s : m.S) (cl : Option Std.U128) : ∃ r, m.sampled_floor_usdc s cl = ok r := by
  cases hs : m.sampleFloor s with
  | none => exact ⟨_, hm.sampled_floor_none s cl hs⟩
  | some f =>
    cases cl with
    | none => exact ⟨_, hm.sampled_floor_unconverted s f hs⟩
    | some l =>
      obtain ⟨r, hr⟩ := hf f l 9#u8
      cases r with
      | Ok v => exact ⟨_, hm.sampled_floor_converted s f l v hs hr⟩
      | Err e => exact ⟨_, hm.sampled_floor_refused s f l e hs hr⟩

/-- A joint observation that `clamp_sampled_via` returns has a cap at most that of the
    observation it was given. -/
theorem clamp_never_raises (hm : Refines m) (hf : ∀ f l d, ∃ r, m.floorUsdc f l d = ok r)
    {s : m.S} {lower : Std.U128} {dual : Bool} {k k' : m.K}
    (hc : m.clamp_sampled_via s lower dual k = ok (.Ok k')) : (m.kCap k').val ≤ (m.kCap k).val := by
  obtain ⟨r, hr⟩ := sampled_floor_returns hm hf s (some lower)
  cases r with
  | Err e => rw [hm.clamp_refused s lower dual k e hr] at hc; cases Result.ok_injective hc
  | Ok o =>
    cases o with
    | none => rw [hm.clamp_none s lower dual k hr]
        at hc; cases Result.ok_injective hc; exact Nat.le_refl _
    | some fl =>
      cases dual with
      | false =>
        obtain ⟨k2, hk2, hl⟩ := hm.clamp_single s lower k fl hr
        rw [hk2] at hc; cases Result.ok_injective hc; exact lowered_le hl
      | true =>
        cases hp : isPoint (m.sampleSupport s) with
        | true =>
          obtain ⟨k2, hk2, hl⟩ := hm.clamp_dual_point s lower k fl hr hp
          rw [hk2] at hc; cases Result.ok_injective hc; exact lowered_le hl
        | false =>
          obtain ⟨r2, hr2⟩ := hf (m.sampleRawCap s) lower 9#u8
          cases r2 with
          | Err e => rw [hm.clamp_dual_refused s lower k fl e hr hp hr2]
              at hc; cases Result.ok_injective hc
          | Ok v =>
            obtain ⟨k2, hk2, hl⟩ := hm.clamp_dual s lower k fl v hr hp hr2
            rw [hk2] at hc; cases Result.ok_injective hc; exact lowered_le hl

/-- The collateral observation that `finish_route_collateral` returns, with or without a refusal,
    has a cap at most that of the observation it was given. -/
theorem finish_route_never_raises (hm : Refines m) {c c' : m.C} {oc : Std.U128} {clamp : Bool}
    {ps cs : Option (Std.U32 × Std.U32) × Bool} {r : core.result.Result Unit m.E}
    (ho : ∃ v, m.overlap ps cs = ok v)
    (hc : m.finish_route_collateral c oc clamp ps cs = ok (r, c')) :
    (m.cCap c').val ≤ (m.cCap c).val := by
  obtain ⟨v, hv⟩ := ho
  cases v with
  | Err e =>
    rw [hm.finish_route_refused c oc clamp ps cs e hv]
        at hc; cases Result.ok_injective hc; exact Nat.le_refl _
  | Ok w =>
    cases clamp with
    | false => rw [hm.finish_route_kept c oc ps cs w hv]
        at hc; cases Result.ok_injective hc; exact Nat.le_refl _
    | true =>
      obtain ⟨c2, hc2, hl⟩ := hm.finish_route_lowered c oc ps cs w hv
      rw [hc2] at hc; cases Result.ok_injective hc; exact loweredC_le hl

/-- The matcher collateral observation that `finish_sampled_collateral` returns, with or without
    a refusal, has a cap at most that of the observation it was given. -/
theorem finish_sampled_never_raises (hm : Refines m) {k k' : m.K} {o raw : m.S}
    {conv : Option m.S} {cs : Option (Std.U32 × Std.U32) × Bool} {funded : Bool}
    {r : core.result.Result Unit m.E}
    (ho : ∃ v, m.overlap (m.sampleSupport o, m.ordSampled raw conv) cs = ok v)
    (hc : m.finish_sampled_collateral k o raw conv cs funded = ok (r, k')) :
    (m.kCap k').val ≤ (m.kCap k).val := by
  obtain ⟨v, hv⟩ := ho
  have pass : (∃ e, m.sampleDegraded o = 0#u8 ∧ v = .Err e) ∨ m.OverlapPasses o raw conv cs := by
    by_cases hd : m.sampleDegraded o = 0#u8
    · cases v with
      | Err e => exact Or.inl ⟨e, hd, rfl⟩
      | Ok w => exact Or.inr (Or.inr ⟨w, hv⟩)
    · exact Or.inr (Or.inl hd)
  rcases pass with ⟨e, hd, rfl⟩ | hp
  · rw [hm.finish_sampled_refused k o raw conv cs funded e hd hv]
        at hc; cases Result.ok_injective hc
    exact Nat.le_refl _
  · cases hb : (funded && m.convTemporal conv) with
    | true =>
      simp only [Bool.and_eq_true] at hb
      obtain ⟨hf, ht⟩ := hb
      subst hf
      obtain ⟨e, he, -⟩ := hm.finish_sampled_binding k o raw conv cs ht hp
      rw [he] at hc; cases Result.ok_injective hc; exact Nat.le_refl _
    | false =>
      cases hcf : ((m.sampleFloor o).isSome || m.convFloor conv) with
      | false =>
        rw [hm.finish_sampled_kept k o raw conv cs funded hb hp hcf]
            at hc; cases Result.ok_injective hc
        exact Nat.le_refl _
      | true =>
        obtain ⟨k2, hk2, hl⟩ := hm.finish_sampled_lowered k o raw conv cs funded hb hp hcf
        rw [hk2] at hc; cases Result.ok_injective hc; exact lowered_le hl

end Headline.RouteRest
