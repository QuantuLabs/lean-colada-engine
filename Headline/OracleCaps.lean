/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleCaps

/-!
# Headline theorems on the extracted readers, caps and leg supports of `oracle::caps`

Headline theorems on the extracted readers, caps and leg supports of `oracle::caps`, from
`Interface.OracleCaps`: each cap is its stated bound and is applied exactly when its condition
holds; each refusal comes with its condition.

The theorems take the `Refines` statements of `Interface.OracleCaps` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleCaps
open Interface Interface.OracleCaps Spec.OracleCaps RealSpec.RouteRestM

/-- `u64a` returns the little-endian value of the 8 bytes at the offset when they are inside the
    data, and `InvalidInstructionData` when they are not; it never panics. `u16a`, `i64a` and
    `u128a` read 2, 8 (as the 64 bits of an `i64`) and 16 bytes the same way. -/
theorem u64a_reads {m : Model} (h : Refines m) (x : Slice Std.U8) (p : Std.Usize) :
    (p.val + 8 ≤ x.val.length →
      ∃ v, m.u64a x p = ok (.Ok v) ∧ v.val = leNum (x.val.slice p.val (p.val + 8))) ∧
    (x.val.length < p.val + 8 →
      ∃ e, m.u64a x p = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.u64a x p).fits, (h.u64a x p).short⟩

/-- `u16a` returns the little-endian value of the 2 bytes at the offset when they are inside the
    data, and `InvalidInstructionData` when they are not; it never panics. -/
theorem u16a_reads {m : Model} (h : Refines m) (x : Slice Std.U8) (p : Std.Usize) :
    (p.val + 2 ≤ x.val.length →
      ∃ v, m.u16a x p = ok (.Ok v) ∧ v.val = leNum (x.val.slice p.val (p.val + 2))) ∧
    (x.val.length < p.val + 2 →
      ∃ e, m.u16a x p = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.u16a x p).fits, (h.u16a x p).short⟩

/-- `i64a` returns the `i64` whose 64 bits are the little-endian value of the 8 bytes at the
    offset when they are inside the data, and `InvalidInstructionData` when they are not; it never
    panics. -/
theorem i64a_reads {m : Model} (h : Refines m) (x : Slice Std.U8) (p : Std.Usize) :
    (p.val + 8 ≤ x.val.length →
      ∃ v, m.i64a x p = ok (.Ok v) ∧ v.bv.toNat = leNum (x.val.slice p.val (p.val + 8))) ∧
    (x.val.length < p.val + 8 →
      ∃ e, m.i64a x p = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.i64a x p).fits, (h.i64a x p).short⟩

/-- `u128a` returns the little-endian value of the 16 bytes at the offset when they are inside the
    data, and `InvalidInstructionData` when they are not; it never panics. -/
theorem u128a_reads {m : Model} (h : Refines m) (x : Slice Std.U8) (p : Std.Usize) :
    (p.val + 16 ≤ x.val.length →
      ∃ v, m.u128a x p = ok (.Ok v) ∧ v.val = leNum (x.val.slice p.val (p.val + 16))) ∧
    (x.val.length < p.val + 16 →
      ∃ e, m.u128a x p = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.u128a x p).fits, (h.u128a x p).short⟩

/-- The live caps apply exactly to the point mode 3 and the dual mode 5. -/
theorem live_cap_mode_iff {m : Model} (h : Refines m) (mode : Std.U8) :
    m.live_cap_mode mode = ok true ↔ mode.val = 3 ∨ mode.val = 5 := by
  rw [h.live_cap_mode mode, ← liveCapMode_iff]
  constructor
  · intro e; exact Result.ok_injective e
  · intro e; rw [e]

/-- The market cap of a live point is `10 × depth`, saturating at `u128::MAX`: never above
    `10 × depth`, never above `u128::MAX`, exactly `10 × depth` when that fits, never below the
    position cap `3 × depth` of `live_point_cap`; it never panics. -/
theorem live_point_market_cap_bound {m : Model} (h : Refines m) (d : Std.U128) :
    ∃ y, m.live_point_market_cap d = ok y ∧ y.val ≤ 10 * d.val ∧ y.val ≤ u128Max ∧
      (d.val * 10 ≤ u128Max → y.val = 10 * d.val) ∧ livePointCap d.val ≤ y.val := by
  obtain ⟨y, hy, hv⟩ := h.live_point_market_cap d
  refine ⟨y, hy, ?_, ?_, fun hf => ?_, ?_⟩
  · rw [hv]; exact livePointMarketCap_le _
  · rw [hv]; exact satMul_le_max _ _
  · rw [hv]; exact livePointMarketCap_exact hf
  · rw [hv]; exact livePointCap_le_market _

/-- The secure caps are `25 ×` (position) and `35 ×` (shared FeedOI) the floor, each saturating at
    `u128::MAX`: the position cap never exceeds the shared one, both are exact when `35 × floor`
    fits; it never panics. -/
theorem secure_caps_bound {m : Model} (h : Refines m) (f : Std.U128) :
    ∃ a b, m.secure_caps f = ok (a, b) ∧ a.val ≤ b.val ∧ a.val ≤ 25 * f.val ∧
      b.val ≤ 35 * f.val ∧ (f.val * 35 ≤ u128Max → a.val = 25 * f.val ∧ b.val = 35 * f.val) := by
  obtain ⟨a, b, hab, hv⟩ := h.secure_caps f
  have ha : a.val = (secureCaps f.val).1 := by rw [← hv]
  have hb : b.val = (secureCaps f.val).2 := by rw [← hv]
  refine ⟨a, b, hab, ?_, ?_, ?_, fun hf => ?_⟩
  · rw [ha, hb]; exact secureCaps_le _
  · rw [ha]; unfold secureCaps; have := satMul_le f.val 25; simp only; omega
  · rw [hb]; unfold secureCaps; have := satMul_le f.val 35; simp only; omega
  · rw [ha, hb, secureCaps_exact hf]; exact ⟨rfl, rfl⟩

/-- `point_caps` gives the secure caps exactly when the secure lift is set and the sampled caps
    (a tenth and a quarter of the floor) otherwise; in both cases the position cap never exceeds
    the shared cap; it never panics. -/
theorem point_caps_choice {m : Model} (h : Refines m) (f : Std.U128) (lift : Bool) :
    ∃ a b, m.point_caps f lift = ok (a, b) ∧ a.val ≤ b.val ∧
      (lift = true → (a.val, b.val) = secureCaps f.val) ∧
      (lift = false → (a.val, b.val) = sampledCaps f.val ∧ a.val ≤ f.val / 10 ∧
        b.val ≤ f.val / 4) := by
  obtain ⟨a, b, hab, hv⟩ := h.point_caps f lift
  refine ⟨a, b, hab, ?_, fun hl => ?_, fun hl => ?_⟩
  · have := pointCaps_le f.val lift
    rw [← hv] at this; exact this
  · subst hl; rw [hv]; rfl
  · subst hl
    have hs := pointCaps_sampled_le f.val
    rw [← hv] at hs
    exact ⟨by rw [hv]; rfl, hs⟩

/-- `span` returns the two clocks as `u32` when both are in `0 ..= u32::MAX`; it never panics.
    `span_refuses` gives the other case. -/
theorem span_fits {m : Model} (h : Refines m) {start stop : Std.I64}
    (hs : 0 ≤ start.val ∧ start.val ≤ 2 ^ 32 - 1) (he : 0 ≤ stop.val ∧ stop.val ≤ 2 ^ 32 - 1) :
    ∃ p, m.span start stop = ok (.Ok p) ∧ (p.1.val : Int) = start.val ∧
        (p.2.val : Int) = stop.val := by
  have hsp : Spec.OracleCaps.span start.val stop.val = some (start.val.toNat, stop.val.toNat) := by
    unfold Spec.OracleCaps.span
    rw [if_pos ⟨hs.1, hs.2, he.1, he.2⟩]
  obtain ⟨p, hp, hpv⟩ := (h.span start stop).spec_ok (by rw [hsp]; rfl)
  refine ⟨p, hp, ?_, ?_⟩
  · have := congrArg Prod.fst hpv; simp only at this; rw [this]; omega
  · have := congrArg Prod.snd hpv; simp only at this; rw [this]; omega

/-- `span` refuses with `InvalidAccountData` when one of the two clocks is outside
    `0 ..= u32::MAX`; it never panics. -/
theorem span_refuses {m : Model} (h : Refines m) {start stop : Std.I64}
    (hout : ¬ (0 ≤ start.val ∧ start.val ≤ 2 ^ 32 - 1 ∧ 0 ≤ stop.val ∧ stop.val ≤ 2 ^ 32 - 1)) :
    ∃ e, m.span start stop = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hsp : Spec.OracleCaps.span start.val stop.val = none := span_none.mpr hout
  exact (h.span start stop).spec_err (by rw [hsp]; rfl)

/-- `meet` of two intervals is `(max start, min end)`; `None` leaves the other support; it never
    panics. -/
theorem meet_intervals {m : Model} (h : Refines m) (s0 e0 s1 e1 : Std.U32) :
    ∃ s e : Std.U32, m.meet (some (s0, e0)) (some (s1, e1)) = ok (some (s, e)) ∧
      s.val = max s0.val s1.val ∧ e.val = min e0.val e1.val := by
  obtain ⟨c, hc, hv⟩ := h.meet (some (s0, e0)) (some (s1, e1))
  cases c with
  | none => simp [supp, Spec.OracleCaps.meet] at hv
  | some q =>
    obtain ⟨s, e⟩ := q
    simp only [supp, Option.map_some, Spec.OracleCaps.meet, Option.some.injEq,
      Prod.mk.injEq] at hv
    exact ⟨s, e, hc, hv.1, hv.2⟩

/-- `meet` with `None` on either side returns the other support unchanged; it never panics. -/
theorem meet_none {m : Model} (h : Refines m) (a : Option (Std.U32 × Std.U32)) :
    m.meet a none = ok a ∧ m.meet none a = ok a := by
  have key : ∀ c, supp c = supp a → c = a := by
    intro c hc
    rcases c with _ | ⟨s, e⟩ <;> rcases a with _ | ⟨s', e'⟩
    · rfl
    · simp [supp] at hc
    · simp [supp] at hc
    · simp only [supp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      rw [UScalar.eq_of_val_eq hc.1, UScalar.eq_of_val_eq hc.2]
  obtain ⟨c1, h1, v1⟩ := h.meet a none
  obtain ⟨c2, h2, v2⟩ := h.meet none a
  refine ⟨by rw [h1, key c1 (by rw [v1]; exact meet_none_right _)],
    by rw [h2, key c2 (by rw [v2]; exact meet_none_left _)]⟩

/-- `bad` is `InvalidAccountData`. -/
theorem bad_code {m : Model} (h : Refines m) : ∃ e, m.bad = ok e ∧
    m.code e = INVALID_ACCOUNT_DATA :=
  h.bad

end Headline.OracleCaps
