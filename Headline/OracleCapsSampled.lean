/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleCapsSampled

/-!
# Headline theorems on the extracted `sampled_floor_usdc` and `overlap` of `oracle::caps`

Headline theorems on the extracted `sampled_floor_usdc` and `overlap` of `oracle::caps`, from
`Interface.OracleCapsSampled`: the conversion is the stated quotient exactly when its four
conditions hold; the common support of the legs is `POINT` on all-`POINT` legs, is never refused
on an unsampled leg set, is at least 120 s and inside every real leg when accepted on a sampled
set; each refusal comes with its condition.

The theorems take the `Refines` statements of `Interface.OracleCapsSampled` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleCapsSampled
open Interface Interface.OracleCapsSampled Spec.OracleCaps
open Interface.OracleCaps (supp)

/-- `sampled_floor_usdc` converts a floor `F` at a lower price `L` (Q64) with `d` quote decimals
    into `⌊F · L · 10^6 / (10^d · 2^64)⌋` when `d ≤ 18`, `L ≠ 0`, `F · L · 10^6 < 2^256` and
    `⌊F · L · 10^6 / 10^d⌋ < 2^192`; it never panics. -/
theorem sampled_floor_usdc_converts {m : Model} (h : Refines m) (floor lower : Std.U128)
    (d : Std.U8) (hd : d.val ≤ 18) (hl : lower.val ≠ 0)
    (h256 : floor.val * lower.val * 1000000 < 2 ^ 256)
    (h192 : floor.val * lower.val * 1000000 / 10 ^ d.val < 2 ^ 192) :
    ∃ v, m.sampled_floor_usdc floor lower d = ok (.Ok v) ∧
      v.val = floor.val * lower.val * 1000000 / (10 ^ d.val * 2 ^ 64) := by
  have hs : sampledFloorUsdc floor.val lower.val d.val =
      some (floor.val * lower.val * 1000000 / 10 ^ d.val / 2 ^ 64) := by
    unfold sampledFloorUsdc
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨v, hv, hvv⟩ := (h.sampled_floor_usdc floor lower d).spec_ok (by rw [hs]; rfl)
  exact ⟨v, hv, by rw [hvv, Nat.div_div_eq_div_mul]⟩

/-- `sampled_floor_usdc` refuses with `InvalidAccountData` when `d > 18`, `L = 0`,
    `F · L · 10^6 ≥ 2^256` or `⌊F · L · 10^6 / 10^d⌋ ≥ 2^192`; it never panics. -/
theorem sampled_floor_usdc_refuses {m : Model} (h : Refines m) (floor lower : Std.U128)
    (d : Std.U8)
    (hout : 18 < d.val ∨ lower.val = 0 ∨ 2 ^ 256 ≤ floor.val * lower.val * 1000000 ∨
      2 ^ 192 ≤ floor.val * lower.val * 1000000 / 10 ^ d.val) :
    ∃ e, m.sampled_floor_usdc floor lower d = ok (.Err e) ∧
      m.code e = Interface.OracleCaps.INVALID_ACCOUNT_DATA := by
  have hs := (sampledFloorUsdc_none_iff floor.val lower.val d.val).mpr hout
  exact (h.sampled_floor_usdc floor lower d).spec_err (by rw [hs]; rfl)

/-- At six quote decimals and the unit price `L = 2^64`, an accepted conversion is the floor
    itself. -/
theorem sampled_floor_usdc_unit {m : Model} (h : Refines m) {floor lower : Std.U128}
    {d : Std.U8} (hl : lower.val = 2 ^ 64) (hd : d.val = 6) {v : Std.U128}
    (hx : m.sampled_floor_usdc floor lower d = ok (.Ok v)) : v.val = floor.val := by
  have e := (h.sampled_floor_usdc floor lower d).ok_spec hx
  have hs : sampledFloorUsdc floor.val lower.val d.val = some v.val := by
    generalize sampledFloorUsdc floor.val lower.val d.val = o at e ⊢
    cases o with
    | none => cases e
    | some w =>
      simp only [Interface.OracleCaps.orBad, Except.ok.injEq] at e
      rw [e]
  rw [hl, hd] at hs
  exact sampledFloorUsdc_unit hs

/-- A non-empty leg list whose legs are all `POINT` gives `POINT`; it never panics. -/
theorem overlap_point {m : Model} (h : Refines m) (legs : Slice (Option (Std.U32 × Std.U32) × Bool))
    (hne : legs.val ≠ []) (hp : ∀ l ∈ legs.val, supp l.1 = point) :
    ∃ c, m.overlap legs = ok (.Ok c) ∧ supp c = point := by
  have hr : real (legs.val.map leg) = [] := by
    unfold real
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    simp [leg, hp l hl]
  have hm : legs.val.map leg ≠ [] := by simpa using hne
  have hs := Spec.OracleCaps.overlap_all_point hm hr
  exact (h.overlap legs).spec_ok (by rw [hs]; rfl)

/-- `overlap` refuses with `InvalidAccountData` on a sampled leg set (more than one real leg or a
    `POINT` leg, and a sampled real leg) when a real leg has no support or the common support is
    missing, inverted or shorter than 120 s; it never panics. -/
theorem overlap_refuses {m : Model} (h : Refines m)
    (legs : Slice (Option (Std.U32 × Std.U32) × Bool))
    (hs : sampledSet (legs.val.map leg) = true)
    (hc : (real (legs.val.map leg)).any (fun l => l.1.isNone) = true ∨
      short (common (legs.val.map leg)) = true) :
    ∃ e, m.overlap legs = ok (.Err e) ∧ m.code e = Interface.OracleCaps.INVALID_ACCOUNT_DATA :=
  (h.overlap legs).spec_err
    (by rw [(Spec.OracleCaps.overlap_none_iff_any _).mpr ⟨hs, hc⟩]; rfl)

/-- Every refusal of `overlap` is `InvalidAccountData`, on a sampled leg set with a real leg
    without support or a common support missing, inverted or shorter than 120 s. -/
theorem overlap_refusal {m : Model} (h : Refines m)
    {legs : Slice (Option (Std.U32 × Std.U32) × Bool)}
    {e : m.E} (hx : m.overlap legs = ok (.Err e)) :
    m.code e = Interface.OracleCaps.INVALID_ACCOUNT_DATA ∧ sampledSet (legs.val.map leg) = true ∧
      ((real (legs.val.map leg)).any (fun l => l.1.isNone) = true ∨
        short (common (legs.val.map leg)) = true) := by
  have he := (h.overlap legs).err_spec hx
  have hn : overlap (legs.val.map leg) = none := by
    generalize overlap (legs.val.map leg) = o at he ⊢
    cases o with
    | none => rfl
    | some w => cases he
  refine ⟨?_, (Spec.OracleCaps.overlap_none_iff_any _).mp hn⟩
  rw [hn] at he
  simp only [Interface.OracleCaps.orBad, Except.error.injEq] at he
  exact he.symm

/-- On an unsampled leg set that is not all-`POINT`, `overlap` never refuses: it returns `None`
    when a real leg has no support, else the common support of the real legs. -/
theorem overlap_unsampled_accepts {m : Model} (h : Refines m)
    (legs : Slice (Option (Std.U32 × Std.U32) × Bool))
    (hs : sampledSet (legs.val.map leg) = false)
    (h1 : ¬ (real (legs.val.map leg) = [] ∧ legs.val.map leg ≠ [])) :
    ∃ c, m.overlap legs = ok (.Ok c) ∧
      supp c = (if (real (legs.val.map leg)).any (fun l => l.1.isNone) then none
        else common (legs.val.map leg)) :=
  (h.overlap legs).spec_ok (by rw [Spec.OracleCaps.overlap_unsampled hs h1]; rfl)

/-- An accepted sampled leg set returns a common support `(s, e)` with `s ≤ e` and at least 120 s
    long, inside the interval of every leg that is not `POINT`. -/
theorem overlap_sampled_inside {m : Model} (h : Refines m)
    {legs : Slice (Option (Std.U32 × Std.U32) × Bool)} {c : Option (Std.U32 × Std.U32)}
    (hx : m.overlap legs = ok (.Ok c)) (hs : sampledSet (legs.val.map leg) = true) :
    ∃ s e, supp c = some (s, e) ∧ s ≤ e ∧ 120 ≤ e - s ∧
      ∀ l ∈ legs.val, supp l.1 ≠ point → ∃ s1 e1, supp l.1 = some (s1, e1) ∧ s1 ≤ s ∧ e ≤ e1 := by
  have e0 := (h.overlap legs).ok_spec hx
  have ho : overlap (legs.val.map leg) = some (supp c) := by
    generalize overlap (legs.val.map leg) = o at e0 ⊢
    cases o with
    | none => cases e0
    | some w =>
      simp only [Interface.OracleCaps.orBad, Except.ok.injEq] at e0
      rw [e0]
  have hr : real (legs.val.map leg) ≠ [] := by
    intro h0
    simp [sampledSet, h0] at hs
  obtain ⟨s, e, hc, hse, h120, hin⟩ := Spec.OracleCaps.overlap_sampled_common ho hr hs
  refine ⟨s, e, hc, hse, h120, fun l hl hp => ?_⟩
  exact hin (leg l) (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl, rfl⟩, decide_eq_true hp⟩)

end Headline.OracleCapsSampled
