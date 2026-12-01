/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleCapsSampled
public import Spec.CapsHelpers

/-!
# Headline theorems on the extracted `sampled_floor_usdc` and `overlap` of `oracle::caps`

Headline theorems on the extracted `sampled_floor_usdc` and `overlap` of `oracle::caps`, from
`Interface.OracleCapsSampled`: the conversion is the stated quotient exactly when its four
conditions hold; the common support of the legs is `POINT` on all-`POINT` legs, is never refused
on an unsampled leg set, is at least 120 s and inside every real leg when accepted on a sampled
set; each refusal comes with its condition.

The theorems take the `Refines` statements of `Interface.OracleCapsSampled` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.

The last group is on the specification `divLimbsAt` of `div_limbs` alone (`oracle/caps.rs:80` at
5b65de6c; `Interface.CapsHelpers` states the extracted function's limbs equal to it): for a
divisor up to `2^64` and a starting remainder `rem` below it, the limbs are the quotient of
`rem · 2^320` plus the five-limb number and the last remainder its remainder; above `2^64` they
are not the quotient.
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

open RealSpec.CapsHelpers (divStep divLimbsAt)

/-- The five steps of `div_limbs` (caps.rs:81–84) on the limbs `[w₀, w₁, w₂, w₃, w₄]` (least
    significant first, the Rust array's order; the loop reads `wide[4]` first) and the starting
    remainder `rem`, written out: each step keeps the low 64 bits of the shifted remainder. -/
theorem divLimbs_fold_five (divisor rem w0 w1 w2 w3 w4 : Nat) :
    let v4 := rem % 2 ^ 64 * 2 ^ 64 + w4
    let v3 := v4 % divisor % 2 ^ 64 * 2 ^ 64 + w3
    let v2 := v3 % divisor % 2 ^ 64 * 2 ^ 64 + w2
    let v1 := v2 % divisor % 2 ^ 64 * 2 ^ 64 + w1
    let v0 := v1 % divisor % 2 ^ 64 * 2 ^ 64 + w0
    [4, 3, 2, 1, 0].foldl (divStep divisor) ([w0, w1, w2, w3, w4], rem) =
      ([v0 / divisor % 2 ^ 64, v1 / divisor % 2 ^ 64, v2 / divisor % 2 ^ 64,
        v3 / divisor % 2 ^ 64, v4 / divisor % 2 ^ 64], v0 % divisor) :=
  rfl

/-- `div_limbs` (caps.rs:80, at 5b65de6c) as a long division, on five limbs `[w₀, …, w₄]` (least
    significant first, the Rust array's order) for a divisor in `(0, 2^64]` and a starting
    remainder below it: no step loses a bit (the shifted remainder fits in 128 bits and each
    quotient is below `2^64`), the limbs returned are the base-`2^64` digits of `⌊N / divisor⌋`,
    and the remainder after the last step is `N mod divisor`, where
    `N = rem · 2^320 + w₀ + 2^64 · w₁ + 2^128 · w₂ + 2^192 · w₃ + 2^256 · w₄`. The Rust function
    returns the limbs only. A witness of the hypotheses is
    `RealSpec.CapsHelpers.divLimbsAt_witness`; above `2^64` the limbs are not the quotient
    (`divLimbsAt_above_two_pow_64`). -/
theorem divLimbs_fold_div {divisor rem w0 w1 w2 w3 w4 : Nat} (hd : 0 < divisor)
    (hd64 : divisor ≤ 2 ^ 64) (hr : rem < divisor) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64)
    (h2 : w2 < 2 ^ 64) (h3 : w3 < 2 ^ 64) (h4 : w4 < 2 ^ 64) :
    ∃ q0 q1 q2 q3 q4,
      [4, 3, 2, 1, 0].foldl (divStep divisor) ([w0, w1, w2, w3, w4], rem) =
        ([q0, q1, q2, q3, q4],
          (rem * 2 ^ 320 + w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4) %
            divisor) ∧
      q0 < 2 ^ 64 ∧ q1 < 2 ^ 64 ∧ q2 < 2 ^ 64 ∧ q3 < 2 ^ 64 ∧ q4 < 2 ^ 64 ∧
      q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 + 2 ^ 192 * q3 + 2 ^ 256 * q4 =
        (rem * 2 ^ 320 + w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4) /
          divisor := by
  have step : ∀ r w : Nat, r < divisor → w < 2 ^ 64 →
      (r % 2 ^ 64 * 2 ^ 64 + w) / divisor % 2 ^ 64 = (r * 2 ^ 64 + w) / divisor ∧
      (r * 2 ^ 64 + w) / divisor < 2 ^ 64 ∧
      (r % 2 ^ 64 * 2 ^ 64 + w) % divisor = (r * 2 ^ 64 + w) % divisor ∧
      (r * 2 ^ 64 + w) % divisor < divisor ∧
      divisor * ((r * 2 ^ 64 + w) / divisor) + (r * 2 ^ 64 + w) % divisor = r * 2 ^ 64 + w := by
    intro r w hr hw
    have hm : r % 2 ^ 64 = r := Nat.mod_eq_of_lt (by omega)
    have hlt : (r * 2 ^ 64 + w) / divisor < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul hd]
      have : (r + 1) * 2 ^ 64 ≤ divisor * 2 ^ 64 := Nat.mul_le_mul_right _ hr
      omega
    rw [hm, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, hlt, rfl, Nat.mod_lt _ hd, Nat.div_add_mod _ _⟩
  simp only [divLimbs_fold_five]
  obtain ⟨e4, b4, f4, m4, k4⟩ := step rem w4 hr h4
  rw [e4, f4]
  obtain ⟨q4, hq4⟩ : ∃ q, (rem * 2 ^ 64 + w4) / divisor = q := ⟨_, rfl⟩
  obtain ⟨r4, hr4⟩ : ∃ r, (rem * 2 ^ 64 + w4) % divisor = r := ⟨_, rfl⟩
  rw [hq4] at b4 k4 ⊢
  rw [hr4] at m4 k4 ⊢
  obtain ⟨e3, b3, f3, m3, k3⟩ := step r4 w3 m4 h3
  rw [e3, f3]
  obtain ⟨q3, hq3⟩ : ∃ q, (r4 * 2 ^ 64 + w3) / divisor = q := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ r, (r4 * 2 ^ 64 + w3) % divisor = r := ⟨_, rfl⟩
  rw [hq3] at b3 k3 ⊢
  rw [hr3] at m3 k3 ⊢
  obtain ⟨e2, b2, f2, m2, k2⟩ := step r3 w2 m3 h2
  rw [e2, f2]
  obtain ⟨q2, hq2⟩ : ∃ q, (r3 * 2 ^ 64 + w2) / divisor = q := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r, (r3 * 2 ^ 64 + w2) % divisor = r := ⟨_, rfl⟩
  rw [hq2] at b2 k2 ⊢
  rw [hr2] at m2 k2 ⊢
  obtain ⟨e1, b1, f1, m1, k1⟩ := step r2 w1 m2 h1
  rw [e1, f1]
  obtain ⟨q1, hq1⟩ : ∃ q, (r2 * 2 ^ 64 + w1) / divisor = q := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r, (r2 * 2 ^ 64 + w1) % divisor = r := ⟨_, rfl⟩
  rw [hq1] at b1 k1 ⊢
  rw [hr1] at m1 k1 ⊢
  obtain ⟨e0, b0, f0, m0, k0⟩ := step r1 w0 m1 h0
  rw [e0, f0]
  obtain ⟨q0, hq0⟩ : ∃ q, (r1 * 2 ^ 64 + w0) / divisor = q := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ r, (r1 * 2 ^ 64 + w0) % divisor = r := ⟨_, rfl⟩
  rw [hq0] at b0 k0 ⊢
  rw [hr0] at m0 k0 ⊢
  have hN : r0 + divisor * (q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 + 2 ^ 192 * q3 + 2 ^ 256 * q4) =
      rem * 2 ^ 320 + w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4 := by
    simp only [Nat.mul_add, Nat.mul_left_comm divisor]
    generalize divisor * q0 = a0 at k0 ⊢
    generalize divisor * q1 = a1 at k1 ⊢
    generalize divisor * q2 = a2 at k2 ⊢
    generalize divisor * q3 = a3 at k3 ⊢
    generalize divisor * q4 = a4 at k4 ⊢
    omega
  obtain ⟨hq, hrem⟩ := (Nat.div_mod_unique hd).mpr ⟨hN, m0⟩
  exact ⟨q0, q1, q2, q3, q4, by rw [hrem], b0, b1, b2, b3, b4, hq.symm⟩

/-- `divLimbsAt` (the answer of `div_limbs`) for a divisor in `(0, 2^64]` and a starting remainder
    below it: the limbs `[q₀, …, q₄]` are the base-`2^64` digits of
    `⌊(rem · 2^320 + w₀ + 2^64 · w₁ + 2^128 · w₂ + 2^192 · w₃ + 2^256 · w₄) / divisor⌋`
    (`divLimbs_fold_div`). -/
theorem divLimbsAt_div {divisor rem w0 w1 w2 w3 w4 : Nat} (hd : 0 < divisor)
    (hd64 : divisor ≤ 2 ^ 64) (hr : rem < divisor) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64)
    (h2 : w2 < 2 ^ 64) (h3 : w3 < 2 ^ 64) (h4 : w4 < 2 ^ 64) :
    ∃ q0 q1 q2 q3 q4, divLimbsAt [w0, w1, w2, w3, w4] divisor rem = some [q0, q1, q2, q3, q4] ∧
      q0 < 2 ^ 64 ∧ q1 < 2 ^ 64 ∧ q2 < 2 ^ 64 ∧ q3 < 2 ^ 64 ∧ q4 < 2 ^ 64 ∧
      q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 + 2 ^ 192 * q3 + 2 ^ 256 * q4 =
        (rem * 2 ^ 320 + w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4) /
          divisor := by
  obtain ⟨q0, q1, q2, q3, q4, hf, b0, b1, b2, b3, b4, hv⟩ :=
    divLimbs_fold_div hd hd64 hr h0 h1 h2 h3 h4
  refine ⟨q0, q1, q2, q3, q4, ?_, b0, b1, b2, b3, b4, hv⟩
  unfold divLimbsAt
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.pos_iff_ne_zero.mp hd)), hf]

/-- Above `2^64` the limbs of `div_limbs` are not the quotient, by evaluation: the limbs
    `[0, 0, 0, 0, 1]` (the number `2^256`, Rust array order) by `2^64 + 1` from the remainder 0
    give five zero limbs, while `⌊2^256 / (2^64 + 1)⌋ = 2^192 − 2^128 + 2^64 − 1`: the second step's
    remainder `2^64` loses its high bit in the shift. -/
theorem divLimbsAt_above_two_pow_64 :
    divLimbsAt [0, 0, 0, 0, 1] (2 ^ 64 + 1) 0 = some [0, 0, 0, 0, 0] ∧
      2 ^ 256 / (2 ^ 64 + 1) = 2 ^ 192 - 2 ^ 128 + 2 ^ 64 - 1 :=
  ⟨rfl, by decide +kernel⟩

/-- At the caller's divisors: `sampled_floor_usdc` passes `10^d` with `d ≤ 18` (it refuses
    `d > 18` first, caps.rs:56) and the remainder 0 (caps.rs:72–73); there the limbs of
    `div_limbs` are the base-`2^64` digits of `⌊(w₀ + 2^64 · w₁ + … + 2^256 · w₄) / 10^d⌋`. The
    value the caller returns is stated by `sampled_floor_usdc_converts` and
    `sampled_floor_usdc_refuses`, on `Spec.OracleCaps.sampledFloorUsdc`. Witness:
    `divLimbsAt_pow_ten_witness`. -/
theorem divLimbsAt_pow_ten {d w0 w1 w2 w3 w4 : Nat} (hd : d ≤ 18) (h0 : w0 < 2 ^ 64)
    (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64) (h3 : w3 < 2 ^ 64) (h4 : w4 < 2 ^ 64) :
    ∃ q0 q1 q2 q3 q4, divLimbsAt [w0, w1, w2, w3, w4] (10 ^ d) 0 = some [q0, q1, q2, q3, q4] ∧
      q0 < 2 ^ 64 ∧ q1 < 2 ^ 64 ∧ q2 < 2 ^ 64 ∧ q3 < 2 ^ 64 ∧ q4 < 2 ^ 64 ∧
      q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 + 2 ^ 192 * q3 + 2 ^ 256 * q4 =
        (w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4) / 10 ^ d := by
  have hpos : 0 < 10 ^ d := Nat.pow_pos (by decide)
  have hle : 10 ^ d ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hd) (by decide)
  obtain ⟨q0, q1, q2, q3, q4, h, b0, b1, b2, b3, b4, hv⟩ :=
    divLimbsAt_div hpos hle hpos h0 h1 h2 h3 h4
  refine ⟨q0, q1, q2, q3, q4, h, b0, b1, b2, b3, b4, ?_⟩
  rw [hv, Nat.zero_mul, Nat.zero_add]

/-- Witness of `divLimbsAt_pow_ten`, by evaluation: the limbs `[0, 1, 0, 0, 0]` (the number
    `2^64`) by `10^6` give `[⌊2^64 / 10^6⌋, 0, 0, 0, 0]`. -/
theorem divLimbsAt_pow_ten_witness :
    divLimbsAt [0, 1, 0, 0, 0] (10 ^ 6) 0 = some [2 ^ 64 / 10 ^ 6, 0, 0, 0, 0] :=
  rfl

end Headline.OracleCapsSampled
