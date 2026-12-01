/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import Props.QuoteProps

/-!
# Properties of the hand specification of a full quote

Properties of the hand specification of a full quote (`RealSpec.Quote.quoteExecution`): the
premium-cap invariant, the saturating-mode domain, the execution price bounds and the flat case.
Pure integer arithmetic.
-/

namespace RealSpec.Quote

/-- The premium cap of a market, `⌊maxTotal · 2³² / 10⁴⌋` (Q32). -/
def premiumCap (maxTotal : Nat) : Nat := maxTotal * 2 ^ 32 / 10000

/-- For a widening `w < 2¹⁶`, the Q32 conversion never overflows and is `±⌊w · 2³² / 10⁴⌋`. -/
theorem q32_of_small (w : Nat) (hw : w < 2 ^ 16) (neg : Bool) :
    q32FromSignedBps (if neg then -(w : Int) else w) =
      .ok (if neg then -((premiumCap w : Nat) : Int) else (premiumCap w : Nat)) := by
  unfold q32FromSignedBps premiumCap
  have hb : w * 2 ^ 32 / 10000 < 2 ^ 63 := by
    have : w * 2 ^ 32 < 2 ^ 16 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos 32)
    omega
  cases neg
  · simp only [Bool.false_eq_true, ite_false]
    have h1 : ((w : Int) * 2 ^ 32).tdiv 10000 = ((w * 2 ^ 32 / 10000 : Nat) : Int) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [h1]; split_ifs with hc
    · rfl
    · exfalso; omega
  · simp only [ite_true]
    have h1 : (-(w : Int) * 2 ^ 32).tdiv 10000 = -((w * 2 ^ 32 / 10000 : Nat) : Int) := by
      rw [Int.neg_mul, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [h1]; split_ifs with hc
    · rfl
    · exfalso; omega

theorem premiumCap_mono {a b : Nat} (h : a ≤ b) : premiumCap a ≤ premiumCap b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

set_option linter.deprecated false in
theorem q32_pos (w : Nat) (hw : w < 2 ^ 16) :
    q32FromSignedBps (w : Int) = .ok ((premiumCap w : Nat) : Int) := by
  have h := q32_of_small w hw false
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true] at h
  exact h

set_option linter.deprecated false in
theorem q32_neg (w : Nat) (hw : w < 2 ^ 16) :
    q32FromSignedBps (-(w : Int)) = .ok (-((premiumCap w : Nat) : Int)) := by
  have h := q32_of_small w hw true
  rw [if_pos rfl, if_pos rfl] at h
  exact h

set_option linter.deprecated false in
/-- The target premium of a skew is never larger (in absolute value) than the premium cap. -/
theorem derive_le_cap {s : Int} {p d M : Nat} {t : Int} (hM : M < 2 ^ 16)
    (h : deriveInventoryPremium s p d M = .ok t) : t.natAbs ≤ premiumCap M := by
  unfold deriveInventoryPremium at h
  cases hw : inventoryWidening s p d M with
  | error e => rw [hw] at h; cases h
  | ok w =>
    rw [hw] at h
    dsimp only at h
    have hwM := inventoryWidening_le_cap hw
    have hc := premiumCap_mono hwM
    have hw16 : w < 2 ^ 16 := Nat.lt_of_le_of_lt hwM hM
    by_cases hs : s < 0
    · rw [if_pos hs, q32_neg w hw16] at h; cases h; omega
    · rw [if_neg hs, q32_pos w hw16] at h; cases h; omega

set_option linter.deprecated false in
/-- Below `maxTotal < 2¹⁶` and with a non-zero depth the target premium always exists. -/
theorem derive_ok {s : Int} {p d M : Nat} (hM : M < 2 ^ 16) (hd : d ≠ 0) :
    ∃ t, deriveInventoryPremium s p d M = .ok t := by
  have hw : min (s.natAbs * M * 10000 / (d * max p 1)) M < 2 ^ 16 :=
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hM
  unfold deriveInventoryPremium
  rw [inventoryWidening_ok s p d M hd]
  dsimp only
  by_cases hs : s < 0
  · rw [if_pos hs]; exact ⟨_, q32_neg _ hw⟩
  · rw [if_neg hs]; exact ⟨_, q32_pos _ hw⟩

/-- The premium step stays between `prev` and `target`, so it never leaves a cap both respect. -/
theorem smoothed_le_cap {prev target n : Int} {C : Nat} (hp : prev.natAbs ≤ C)
    (ht : target.natAbs ≤ C) (h : smoothedPremium prev target = .ok n) : n.natAbs ≤ C := by
  rcases Int.le_total prev target with hle | hle
  · obtain ⟨n', hn', h1, h2⟩ := smoothedPremium_up hle
    rw [h] at hn'; cases hn'; omega
  · obtain ⟨n', hn', h1, h2⟩ := smoothedPremium_down hle
    rw [h] at hn'; cases hn'; omega

set_option linter.deprecated false in
/-- Premium-cap invariant: a state whose premium is within the cap of its market moves to a state
    whose premium is within the same cap. -/
theorem inventoryTransition_prem_cap {m : Market} {b : Runtime} {delta ns np : Int}
    (hM : m.maxTotal < 2 ^ 16) (hprev : b.prem.natAbs ≤ premiumCap m.maxTotal)
    (h : inventoryTransition m b delta = .ok (ns, np)) : np.natAbs ≤ premiumCap m.maxTotal := by
  unfold inventoryTransition at h
  dsimp only at h
  by_cases h1 : -2 ^ 63 ≤ b.skew + delta ∧ b.skew + delta < 2 ^ 63
  · rw [if_neg (not_not_intro h1)] at h
    by_cases h2 : b.skew + delta = 0
    · rw [if_pos h2] at h; cases h; exact Nat.zero_le _
    · rw [if_neg h2] at h
      cases hd : deriveInventoryPremium (b.skew + delta) m.power b.depth m.maxTotal with
      | error e => rw [hd] at h; cases h
      | ok t =>
        rw [hd] at h
        obtain ⟨n, hn⟩ : ∃ n, smoothedPremium b.prem t = .ok n := ⟨_, rfl⟩
        dsimp only at h
        rw [hn] at h
        cases h
        exact smoothed_le_cap hprev (derive_le_cap hM hd) hn
  · rw [if_pos h1] at h; cases h

set_option linter.deprecated false in
/-- The transition is refused exactly when the new skew leaves `i64` (`Overflow`) or, for a
    non-zero new skew, when the depth is zero (`InvalidState`). -/
theorem inventoryTransition_ok_iff (m : Market) (b : Runtime) (delta : Int)
    (hM : m.maxTotal < 2 ^ 16) :
    (∃ r, inventoryTransition m b delta = .ok r) ↔
      (-2 ^ 63 ≤ b.skew + delta ∧ b.skew + delta < 2 ^ 63) ∧
          (b.skew + delta = 0 ∨ b.depth ≠ 0) := by
  unfold inventoryTransition
  dsimp only
  by_cases h1 : -2 ^ 63 ≤ b.skew + delta ∧ b.skew + delta < 2 ^ 63
  · rw [if_neg (not_not_intro h1)]
    by_cases h2 : b.skew + delta = 0
    · rw [if_pos h2]; exact ⟨fun _ => ⟨h1, Or.inl h2⟩, fun _ => ⟨_, rfl⟩⟩
    · rw [if_neg h2]
      by_cases hd : b.depth = 0
      · have he : deriveInventoryPremium (b.skew + delta) m.power b.depth m.maxTotal =
            .error INVALID_STATE := by
          rw [hd]; rfl
        rw [he]
        refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨_, h3⟩ => absurd hd (h3.resolve_left h2)⟩
        cases hr
      · obtain ⟨t, ht⟩ := derive_ok (s := b.skew + delta) (p := m.power) hM hd
        rw [ht]
        exact ⟨fun _ => ⟨h1, Or.inr hd⟩, fun _ => ⟨_, rfl⟩⟩
  · rw [if_pos h1]
    refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨h3, _⟩ => absurd h3 h1⟩
    cases hr

/-- A zero depth refuses the total spread. -/
theorem effectiveTotalSpread_depth0 (base mt p vm ve : Nat) (s : Int) :
    effectiveTotalSpread base mt p 0 vm ve s = .error INVALID_STATE := rfl

/-- The saturating premium step always answers. -/
theorem applyPremium_sat_ok (price : Nat) (prem : Int) :
    ∃ r, applyPremium price prem true = .ok r := ⟨_, rfl⟩

set_option linter.deprecated false in
/-- A premium-moved price is in `[1, u64::MAX]`. -/
theorem applyPremium_range {price : Nat} {prem : Int} {sat : Bool} {mark : Nat}
    (h : applyPremium price prem sat = .ok mark) : 1 ≤ mark ∧ mark ≤ U64_MAX := by
  unfold applyPremium at h
  dsimp only at h
  unfold U64_MAX at *
  cases sat
  · rw [if_neg Bool.false_ne_true] at h
    split_ifs at h with h1
    cases h
    omega
  · rw [if_pos rfl] at h
    cases h
    omega

set_option linter.deprecated false in
/-- With no premium, an in-range price is unchanged. -/
theorem applyPremium_zero {price : Nat} (sat : Bool) (h1 : 1 ≤ price) (h2 : price ≤ U64_MAX) :
    applyPremium price 0 sat = .ok price := by
  unfold applyPremium
  dsimp only
  have e : ((price : Int) + (price : Int) * 0 / 2 ^ 32) = price := by omega
  rw [e]
  cases sat
  · rw [if_neg Bool.false_ne_true, if_neg (by omega)]; rfl
  · rw [if_pos rfl]
    have e2 : max 1 (min (price : Int) (U64_MAX : Int)) = price := by omega
    rw [e2]; rfl

set_option linter.deprecated false in
/-- A zero spread leaves an in-range price unchanged, for both sides and both modes. -/
theorem applySpread_zero {mark : Nat} (size : Int) (sat : Bool) (h1 : 1 ≤ mark)
    (h2 : mark ≤ U64_MAX) : applySpread mark 0 size sat = .ok mark := by
  have hs : spreadAmount mark 0 = 0 := by
    unfold spreadAmount; rw [Nat.mul_zero, Nat.zero_div, Nat.zero_mod]
  unfold applySpread
  dsimp only
  rw [hs, Nat.add_zero, Nat.sub_zero]
  cases sat
  · rw [if_neg Bool.false_ne_true]
    by_cases hz : 0 < size
    · rw [if_pos hz, if_pos h2]
    · rw [if_neg hz, if_pos (Nat.zero_le _)]
  · rw [if_pos rfl]
    by_cases hz : 0 < size
    · rw [if_pos hz, Nat.min_eq_left h2]
    · rw [if_neg hz, Nat.max_eq_left h1]

/-- Execution bounds: the quote's state is the transition's; the mark (point moved by the new
    premium) is in `[1, u64::MAX]`; the total spread is in `[base, max(base, maxTotal)]`; a buyer's
    execution price is at least the mark and a seller's at most the mark. -/
theorem quoteExecution_bounds {m : Market} {b : Runtime} {delta : Int} {sat : Bool} {q : Quote}
    (h : quoteExecution m b delta sat = .ok q) :
    inventoryTransition m b delta = .ok (q.nextSkew, q.nextPrem) ∧
    ∃ mark, applyPremium b.point q.nextPrem sat = .ok mark ∧ 1 ≤ mark ∧ mark ≤ U64_MAX ∧
      m.spread ≤ q.totalSpread ∧ q.totalSpread ≤ max m.spread m.maxTotal ∧
      (0 < delta → mark ≤ q.execPrice) ∧ (delta ≤ 0 → q.execPrice ≤ mark) := by
  unfold quoteExecution at h
  cases htr : inventoryTransition m b delta with
  | error e => rw [htr] at h; cases h
  | ok r =>
    obtain ⟨ns, np⟩ := r
    rw [htr] at h
    dsimp only at h
    cases hmark : applyPremium b.point np sat with
    | error e => rw [hmark] at h; cases h
    | ok mark =>
      rw [hmark] at h
      dsimp only at h
      cases htot : effectiveTotalSpread m.spread m.maxTotal m.power b.depth
          m.volMult b.volEma ns with
      | error e => rw [htot] at h; cases h
      | ok total =>
        rw [htot] at h
        dsimp only at h
        cases hex : applySpread mark total delta sat with
        | error e => rw [hex] at h; cases h
        | ok ex =>
          rw [hex] at h
          cases h
          obtain ⟨h1, h2⟩ := applyPremium_range hmark
          obtain ⟨h3, h4⟩ := effectiveTotalSpread_bounds htot
          exact ⟨rfl, mark, hmark, h1, h2, h3, h4, fun hs => applySpread_buyer h2 hs hex,
            fun hs => applySpread_seller h1 hs hex⟩

set_option linter.deprecated false in
/-- Flat case: base spread 0, no volatility, a trade that brings the skew back to 0 and an
    in-range point give total spread 0, premium 0 and execution price = point. -/
theorem quoteExecution_flat {m : Market} {b : Runtime} {delta : Int} {sat : Bool} {q : Quote}
    (hs : m.spread = 0) (hv : b.volEma = 0) (h0 : b.skew + delta = 0)
    (hp1 : 1 ≤ b.point) (hp2 : b.point ≤ U64_MAX)
    (h : quoteExecution m b delta sat = .ok q) :
    q.totalSpread = 0 ∧ q.nextSkew = 0 ∧ q.nextPrem = 0 ∧ q.execPrice = b.point := by
  have htr : inventoryTransition m b delta = .ok (0, 0) := by
    have hfit : -2 ^ 63 ≤ b.skew + delta ∧ b.skew + delta < 2 ^ 63 := by omega
    unfold inventoryTransition
    dsimp only
    rw [if_neg (not_not_intro hfit), if_pos h0, h0]
  unfold quoteExecution at h
  rw [htr] at h
  dsimp only at h
  rw [applyPremium_zero sat hp1 hp2] at h
  dsimp only at h
  by_cases hd : b.depth = 0
  · rw [hd, effectiveTotalSpread_depth0] at h; cases h
  · rw [hs, hv, effectiveTotalSpread_base0_flat _ _ _ _ hd] at h
    dsimp only at h
    rw [applySpread_zero delta sat hp1 hp2] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

set_option linter.deprecated false in
/-- The transition is only ever refused with `Overflow` or `InvalidState`. -/
theorem inventoryTransition_error {m : Market} {b : Runtime} {delta : Int} {e : Nat}
    (h : inventoryTransition m b delta = .error e) : e = OVERFLOW ∨ e = INVALID_STATE := by
  unfold inventoryTransition at h
  dsimp only at h
  by_cases h1 : -2 ^ 63 ≤ b.skew + delta ∧ b.skew + delta < 2 ^ 63
  · rw [if_neg (not_not_intro h1)] at h
    by_cases h2 : b.skew + delta = 0
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      cases hd : deriveInventoryPremium (b.skew + delta) m.power b.depth m.maxTotal with
      | error e' =>
        rw [hd] at h; cases h
        unfold deriveInventoryPremium at hd
        cases hw : inventoryWidening (b.skew + delta) m.power b.depth m.maxTotal with
        | error e'' => rw [hw] at hd; cases hd; exact Or.inr (inventoryWidening_error hw).2
        | ok w =>
          rw [hw] at hd
          dsimp only at hd
          unfold q32FromSignedBps at hd
          dsimp only at hd
          split_ifs at hd <;> (cases hd; exact Or.inl rfl)
      | ok t =>
        rw [hd] at h
        obtain ⟨n, hn⟩ : ∃ n, smoothedPremium b.prem t = .ok n := ⟨_, rfl⟩
        dsimp only at h
        rw [hn] at h
        cases h
  · rw [if_pos h1] at h; cases h; exact Or.inl rfl

/-- Saturating-mode domain: below `maxTotal < 2¹⁶` a quote is given exactly when the new skew
    fits `i64` and the depth is not zero. -/
theorem quoteExecution_sat_ok_iff (m : Market) (b : Runtime) (delta : Int)
    (hM : m.maxTotal < 2 ^ 16) :
    (∃ q, quoteExecution m b delta true = .ok q) ↔
      (-2 ^ 63 ≤ b.skew + delta ∧ b.skew + delta < 2 ^ 63) ∧ b.depth ≠ 0 := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨htr, mark, hmark, -⟩ := quoteExecution_bounds h
    have hfit := ((inventoryTransition_ok_iff m b delta hM).1 ⟨_, htr⟩).1
    refine ⟨hfit, fun hd => ?_⟩
    unfold quoteExecution at h
    rw [htr] at h
    dsimp only at h
    rw [hmark] at h
    dsimp only at h
    rw [hd, effectiveTotalSpread_depth0] at h
    cases h
  · rintro ⟨hfit, hd⟩
    obtain ⟨⟨ns, np⟩, htr⟩ := (inventoryTransition_ok_iff m b delta hM).2 ⟨hfit, Or.inr hd⟩
    obtain ⟨mark, hmark⟩ := applyPremium_sat_ok b.point np
    obtain ⟨t, ht⟩ := effectiveTotalSpread_ok_of_depth (base := m.spread) (mt := m.maxTotal)
      (p := m.power) (vm := m.volMult) (ve := b.volEma) ns hd
    obtain ⟨ex, hex⟩ := applySpread_sat_ok mark t delta
    unfold quoteExecution
    rw [htr]
    dsimp only
    rw [hmark]
    dsimp only
    rw [ht]
    dsimp only
    rw [hex]
    exact ⟨_, rfl⟩

/-- Saturating mode refuses only with `Overflow` (new skew outside `i64`) or `InvalidState`
    (zero depth). -/
theorem quoteExecution_sat_error {m : Market} {b : Runtime} {delta : Int} {e : Nat}
    (h : quoteExecution m b delta true = .error e) : e = OVERFLOW ∨ e = INVALID_STATE := by
  unfold quoteExecution at h
  cases htr : inventoryTransition m b delta with
  | error e' =>
    rw [htr] at h; cases h
    exact inventoryTransition_error htr
  | ok r =>
    obtain ⟨ns, np⟩ := r
    rw [htr] at h
    dsimp only at h
    obtain ⟨mark, hmark⟩ := applyPremium_sat_ok b.point np
    rw [hmark] at h
    dsimp only at h
    cases htot : effectiveTotalSpread m.spread m.maxTotal m.power b.depth m.volMult b.volEma ns with
    | error e' =>
      rw [htot] at h; cases h
      exact Or.inr (effectiveTotalSpread_error htot).2
    | ok t =>
      rw [htot] at h
      dsimp only at h
      obtain ⟨ex, hex⟩ := applySpread_sat_ok mark t delta
      rw [hex] at h
      cases h

set_option linter.deprecated false in
/-- Checked-mode domain (sufficient): inside the creation bounds (`spread ≤ maxTotal ≤ 5000`), with
    the premium inside its cap (kept by every transition, `inventoryTransition_prem_cap`), a point
    in `[2, 2⁶²]`, a new skew that fits `i64` and a non-zero depth, the checked quote never
    overflows. -/
theorem quoteExecution_checked_ok (m : Market) (b : Runtime) (delta : Int)
    (hsp : m.spread ≤ m.maxTotal) (hM : m.maxTotal ≤ 5000)
    (hprem : b.prem.natAbs ≤ premiumCap m.maxTotal)
    (hp1 : 2 ≤ b.point) (hp2 : b.point ≤ 2 ^ 62)
    (hfit : -2 ^ 63 ≤ b.skew + delta ∧ b.skew + delta < 2 ^ 63) (hd : b.depth ≠ 0) :
    ∃ q, quoteExecution m b delta false = .ok q := by
  have hM16 : m.maxTotal < 2 ^ 16 := by omega
  obtain ⟨⟨ns, np⟩, htr⟩ := (inventoryTransition_ok_iff m b delta hM16).2 ⟨hfit, Or.inr hd⟩
  have hnp : np.natAbs ≤ premiumCap m.maxTotal := inventoryTransition_prem_cap hM16 hprem htr
  have hcap : premiumCap m.maxTotal ≤ 2 ^ 31 := by unfold premiumCap; omega
  have hnp' : -(2 : Int) ^ 31 ≤ np ∧ np ≤ 2 ^ 31 := by omega
  have hX : -((b.point : Int) * 2 ^ 31) ≤ (b.point : Int) * np ∧
      (b.point : Int) * np ≤ (b.point : Int) * 2 ^ 31 := by
    constructor
    · have := Int.mul_le_mul_of_nonneg_left hnp'.1 (Int.ofNat_nonneg b.point)
      rw [Int.mul_neg] at this; exact this
    · exact Int.mul_le_mul_of_nonneg_left hnp'.2 (Int.ofNat_nonneg b.point)
  have hmk : ∃ mark, applyPremium b.point np false = .ok mark ∧ mark ≤ 2 ^ 62 + 2 ^ 61 := by
    unfold applyPremium
    dsimp only
    rw [if_neg Bool.false_ne_true]
    generalize (b.point : Int) * np = Y at hX ⊢
    have hr1 : 1 ≤ (b.point : Int) + Y / 2 ^ 32 := by omega
    have hr2 : (b.point : Int) + Y / 2 ^ 32 ≤ 2 ^ 62 + 2 ^ 61 := by omega
    rw [if_neg (by unfold U64_MAX; omega)]
    exact ⟨_, rfl, by omega⟩
  obtain ⟨mark, hmark, hmk2⟩ := hmk
  have hmark1 := (applyPremium_range hmark).1
  obtain ⟨t, ht⟩ := effectiveTotalSpread_ok_of_depth (base := m.spread) (mt := m.maxTotal)
    (p := m.power) (vm := m.volMult) (ve := b.volEma) ns hd
  have ht5 : t ≤ 5000 := by
    have h1 := (effectiveTotalSpread_bounds ht).2
    have h2 : max m.spread m.maxTotal = m.maxTotal := Nat.max_eq_right hsp
    omega
  have hsa : spreadAmount mark t = mark * t / 10000 :=
    spreadAmount_exact (by unfold U64_MAX; omega) (by omega)
  have hmt : mark * t ≤ mark * 5000 := Nat.mul_le_mul_left _ ht5
  have hex : ∃ ex, applySpread mark t delta false = .ok ex := by
    unfold applySpread
    dsimp only
    rw [hsa, if_neg Bool.false_ne_true]
    generalize mark * t = Z at hmt ⊢
    by_cases hz : 0 < delta
    · rw [if_pos hz, if_pos (by unfold U64_MAX; omega)]; exact ⟨_, rfl⟩
    · rw [if_neg hz, if_pos (by omega)]; exact ⟨_, rfl⟩
  obtain ⟨ex, hex⟩ := hex
  unfold quoteExecution
  rw [htr]
  dsimp only
  rw [hmark]
  dsimp only
  rw [ht]
  dsimp only
  rw [hex]
  exact ⟨_, rfl⟩

set_option linter.deprecated false in
/-- The lower point bound of `quoteExecution_checked_ok` is needed: at point 1 with the most
    negative premium of a 5000 bps cap the checked mark is 0 and the step is refused. -/
theorem applyPremium_point1_refused : applyPremium 1 (-(2 ^ 31)) false = .error OVERFLOW := by
  unfold applyPremium
  dsimp only
  have e : ((1 : Nat) : Int) + ((1 : Nat) : Int) * (-(2 ^ 31)) / 2 ^ 32 = 0 := by omega
  rw [e, if_neg Bool.false_ne_true, if_pos (Or.inl (Int.le_refl 0))]

end RealSpec.Quote
