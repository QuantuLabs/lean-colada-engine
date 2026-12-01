/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.QuoteM
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Order.MinMax

/-!
# Properties of the hand specification of the PropAMM pricing at the program candidate 006d4f53

Properties of the hand specification of the PropAMM pricing at the program candidate 006d4f53
(`RealSpec.QuoteM`: spreads in bps · 2³², amounts and premiums rounded against the trader).
Pure integer arithmetic; they carry over to the extracted Rust through the equality theorems kept
outside this repository.

Rust source: `quote/spread.rs` under `programs/engine/src` at commit 006d4f53, as `Spec.QuoteM`
gives it.

Proven on the specification only; `Headline.Quote` and `Headline.QuoteExecution` state them on the
extracted functions.
-/

@[expose] public section

namespace RealSpec.QuoteM

/-! ## Ceiling division -/

theorem ceilDiv_mul_ge (a b : Nat) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

theorem ceilDiv_mul_lt (a b : Nat) (hb : 0 < b) : ceilDiv a b * b < a + b := by
  unfold ceilDiv
  have := Nat.div_mul_le_self (a + b - 1) b
  omega

theorem ceilDiv_le_of_le_mul {a b k : Nat} (hb : 0 < b) (h : a ≤ k * b) : ceilDiv a b ≤ k := by
  unfold ceilDiv
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  rw [Nat.succ_mul]
  omega

theorem le_ceilDiv_of_mul_le {a b k : Nat} (hb : 0 < b) (h : k * b ≤ a) : k ≤ ceilDiv a b := by
  unfold ceilDiv
  apply (Nat.le_div_iff_mul_le hb).mpr
  omega

theorem ceilDiv_mono {a a' b : Nat} (h : a ≤ a') : ceilDiv a b ≤ ceilDiv a' b := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

theorem ceilDiv_zero (b : Nat) (hb : 0 < b) : ceilDiv 0 b = 0 := by
  unfold ceilDiv
  exact Nat.div_eq_of_lt (by omega)

/-- A ceiling division by `d` then by `p` is the ceiling division by `d · p`. -/
theorem ceilDiv_ceilDiv (x d p : Nat) (hd : 0 < d) (hp : 0 < p) :
    ceilDiv (ceilDiv x d) p = ceilDiv x (d * p) := by
  unfold ceilDiv
  rw [← Nat.div_div_eq_div_mul]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e : x + d * (k + 1) - 1 = (x + d - 1) + d * k := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [e, Nat.add_mul_div_left _ _ hd, ← Nat.add_assoc, Nat.add_sub_cancel]

/-- Three steps of long division by `d`, with 16-bit digits, give `⌈n · 2³² / d⌉`: the quotient
    digits `n / d`, `(r₀ · 2¹⁶) / d`, `(r₁ · 2¹⁶) / d` (each `rᵢ` the previous remainder) and one
    more when the last remainder is not zero. -/
theorem long_div_ceil (n d : Nat) (hd : 0 < d) :
    n / d * 2 ^ 32 + n % d * 2 ^ 16 / d * 2 ^ 16 + n % d * 2 ^ 16 % d * 2 ^ 16 / d +
      (if n % d * 2 ^ 16 % d * 2 ^ 16 % d = 0 then 0 else 1) = ceilDiv (n * 2 ^ 32) d := by
  have e0 := Nat.div_add_mod n d
  have e1 := Nat.div_add_mod (n % d * 2 ^ 16) d
  have e2 := Nat.div_add_mod (n % d * 2 ^ 16 % d * 2 ^ 16) d
  have hr2 := Nat.mod_lt (n % d * 2 ^ 16 % d * 2 ^ 16) hd
  have hQ : d * (n / d * 2 ^ 32 + n % d * 2 ^ 16 / d * 2 ^ 16 + n % d * 2 ^ 16 % d * 2 ^ 16 / d) =
      d * (n / d) * 2 ^ 32 + d * (n % d * 2 ^ 16 / d) * 2 ^ 16 +
        d * (n % d * 2 ^ 16 % d * 2 ^ 16 / d) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  have hN : n * 2 ^ 32 + d - 1 = (n % d * 2 ^ 16 % d * 2 ^ 16 % d + d - 1) +
      d * (n / d * 2 ^ 32 + n % d * 2 ^ 16 / d * 2 ^ 16 + n % d * 2 ^ 16 % d * 2 ^ 16 / d) := by
    rw [hQ]; omega
  unfold ceilDiv
  rw [hN, Nat.add_mul_div_left _ _ hd]
  by_cases h0 : n % d * 2 ^ 16 % d * 2 ^ 16 % d = 0
  · have hz : (n % d * 2 ^ 16 % d * 2 ^ 16 % d + d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [hz, ite_cond_eq_true _ _ (eq_true h0), Nat.add_zero, Nat.zero_add]
  · have h1 : (n % d * 2 ^ 16 % d * 2 ^ 16 % d + d - 1) / d = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [h1, ite_cond_eq_false _ _ (eq_false h0), Nat.add_comm 1]

/-! ## Inventory widening -/

theorem wideningQ32_ok (s : Int) (p d c : Nat) (hd : d ≠ 0) :
    wideningQ32 s p d c =
      .ok (min (ceilDiv (s.natAbs * 10000 * c * 2 ^ 32) (d * max p 1)) (c * 2 ^ 32)) := by
  unfold wideningQ32
  simp only [hd, ite_false]

/-- The widening never exceeds its cap, `cap · 2³²`. -/
theorem wideningQ32_le_cap {s : Int} {p d c w : Nat} (h : wideningQ32 s p d c = .ok w) :
    w ≤ c * 2 ^ 32 := by
  by_cases hd : d = 0
  · unfold wideningQ32 at h; simp only [hd, ite_true] at h; cases h
  · rw [wideningQ32_ok s p d c hd] at h
    cases h
    exact Nat.min_le_right _ _

/-- The widening is refused exactly when the depth is zero. -/
theorem wideningQ32_error {s : Int} {p d c e : Nat} (h : wideningQ32 s p d c = .error e) :
    d = 0 ∧ e = INVALID_STATE := by
  by_cases hd : d = 0
  · unfold wideningQ32 at h; simp only [hd, ite_true] at h; cases h; exact ⟨hd, rfl⟩
  · rw [wideningQ32_ok s p d c hd] at h; cases h

/-- The widening grows with the size of the skew. -/
theorem wideningQ32_mono {s₁ s₂ : Int} {p d c w₁ w₂ : Nat} (hs : s₁.natAbs ≤ s₂.natAbs)
    (h₁ : wideningQ32 s₁ p d c = .ok w₁) (h₂ : wideningQ32 s₂ p d c = .ok w₂) : w₁ ≤ w₂ := by
  by_cases hd : d = 0
  · unfold wideningQ32 at h₁; simp only [hd, ite_true] at h₁; cases h₁
  · rw [wideningQ32_ok _ p d c hd] at h₁ h₂
    cases h₁; cases h₂
    apply min_le_min_right
    apply ceilDiv_mono
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))

/-- At zero skew there is no widening. -/
theorem wideningQ32_zero (p d c : Nat) (hd : d ≠ 0) : wideningQ32 0 p d c = .ok 0 := by
  rw [wideningQ32_ok 0 p d c hd]
  have hp := Nat.le_max_right p 1
  have hb : 0 < d * max p 1 := Nat.mul_pos (Nat.pos_of_ne_zero hd) (by omega)
  simp only [Int.natAbs_zero, Nat.zero_mul, ceilDiv_zero _ hb, Nat.zero_min]

/-- Below its cap the widening rounds up: it is the least value whose product with
    `depth · max(power, 1)` reaches `|skew| · 10⁴ · cap · 2³²`. -/
theorem wideningQ32_rounds_up {s : Int} {p d c w : Nat} (h : wideningQ32 s p d c = .ok w)
    (hw : w < c * 2 ^ 32) :
    s.natAbs * 10000 * c * 2 ^ 32 ≤ w * (d * max p 1) ∧
      w * (d * max p 1) < s.natAbs * 10000 * c * 2 ^ 32 + d * max p 1 := by
  by_cases hd : d = 0
  · unfold wideningQ32 at h; simp only [hd, ite_true] at h; cases h
  · rw [wideningQ32_ok s p d c hd] at h
    cases h
    have hp := Nat.le_max_right p 1
    have hb : 0 < d * max p 1 := Nat.mul_pos (Nat.pos_of_ne_zero hd) (by omega)
    have hle : ceilDiv (s.natAbs * 10000 * c * 2 ^ 32) (d * max p 1) ≤ c * 2 ^ 32 := by
      by_contra hlt
      rw [Nat.min_eq_right (by omega)] at hw
      omega
    rw [Nat.min_eq_left hle]
    exact ⟨ceilDiv_mul_ge _ _ hb, ceilDiv_mul_lt _ _ hb⟩

/-! ## Total spread -/

theorem max_sub_eq (base mt : Nat) : mt - base = max base mt - base := by
  rcases Nat.le_total base mt with h1 | h1
  · rw [Nat.max_eq_right h1]
  · rw [Nat.max_eq_left h1]; omega

/-- The total spread is `base · 2³² + min(widening + volatility, headroom)`, the widening taken
    against the cap `maxTotal − base` and the headroom being `(max(base, maxTotal) − base) · 2³²`.
    -/
theorem totalSpreadQ32_eq {base mt p d vm ve : Nat} {s : Int} {t : Nat}
    (h : totalSpreadQ32 base mt p d vm ve s = .ok t) :
    ∃ w, wideningQ32 s p d (mt - base) = .ok w ∧ w ≤ (max base mt - base) * 2 ^ 32 ∧
      t = base * 2 ^ 32 + min (w + ve * vm) ((max base mt - base) * 2 ^ 32) := by
  unfold totalSpreadQ32 at h
  split at h
  · cases h
  rename_i w hw
  simp only [Except.ok.injEq] at h
  subst h
  have hw' := wideningQ32_le_cap hw
  rw [max_sub_eq base mt] at hw'
  refine ⟨w, hw, hw', ?_⟩
  have hb : base ≤ max base mt := Nat.le_max_left _ _
  omega

/-- The total spread is never below the base spread and never above `max(base, maxTotal)`
    (both in bps · 2³²). -/
theorem totalSpreadQ32_bounds {base mt p d vm ve : Nat} {s : Int} {t : Nat}
    (h : totalSpreadQ32 base mt p d vm ve s = .ok t) :
    base * 2 ^ 32 ≤ t ∧ t ≤ max base mt * 2 ^ 32 := by
  obtain ⟨w, -, -, rfl⟩ := totalSpreadQ32_eq h
  have hb : base ≤ max base mt := Nat.le_max_left _ _
  omega

/-- The total spread is refused exactly when the depth is zero. -/
theorem totalSpreadQ32_error {base mt p d vm ve : Nat} {s : Int} {e : Nat}
    (h : totalSpreadQ32 base mt p d vm ve s = .error e) : d = 0 ∧ e = INVALID_STATE := by
  unfold totalSpreadQ32 at h
  split at h
  · rename_i e' he; cases h; exact wideningQ32_error he
  · cases h

theorem totalSpreadQ32_ok_of_depth {base mt p d vm ve : Nat} (s : Int) (hd : d ≠ 0) :
    ∃ t, totalSpreadQ32 base mt p d vm ve s = .ok t := by
  cases h : totalSpreadQ32 base mt p d vm ve s with
  | ok t => exact ⟨t, rfl⟩
  | error e => exact absurd (totalSpreadQ32_error h).1 hd

/-- The total spread grows with the size of the skew. -/
theorem totalSpreadQ32_mono {base mt p d vm ve : Nat} {s₁ s₂ : Int} {t₁ t₂ : Nat}
    (hs : s₁.natAbs ≤ s₂.natAbs)
    (h₁ : totalSpreadQ32 base mt p d vm ve s₁ = .ok t₁)
    (h₂ : totalSpreadQ32 base mt p d vm ve s₂ = .ok t₂) : t₁ ≤ t₂ := by
  obtain ⟨w₁, hw₁, -, rfl⟩ := totalSpreadQ32_eq h₁
  obtain ⟨w₂, hw₂, -, rfl⟩ := totalSpreadQ32_eq h₂
  have := wideningQ32_mono hs hw₁ hw₂
  omega

/-- With base spread 0, no volatility and zero skew the total spread is 0. -/
theorem totalSpreadQ32_base0_flat (mt p d vm : Nat) (hd : d ≠ 0) :
    totalSpreadQ32 0 mt p d vm 0 0 = .ok 0 := by
  unfold totalSpreadQ32
  rw [wideningQ32_zero p d _ hd]
  simp

/-! ## Applying the spread -/

/-- The spread amount rounds up: below `u64::MAX` it is the least amount whose product with
    `2³² · 10⁴` reaches `price · spread`. -/
theorem spreadAmountQ32_rounds_up {price spread : Nat}
    (h : ceilDiv (price * spread) (2 ^ 32 * 10000) ≤ U64_MAX) :
    price * spread ≤ spreadAmountQ32 price spread * (2 ^ 32 * 10000) ∧
      spreadAmountQ32 price spread * (2 ^ 32 * 10000) < price * spread + 2 ^ 32 * 10000 := by
  unfold spreadAmountQ32
  rw [Nat.min_eq_left h]
  exact ⟨ceilDiv_mul_ge _ _ (by decide), ceilDiv_mul_lt _ _ (by decide)⟩

/-- Up to 100 % (`spread ≤ 10⁴ · 2³²`) the spread amount is at most the price. -/
theorem spreadAmountQ32_le_price {price spread : Nat} (hs : spread ≤ 10000 * 2 ^ 32) :
    spreadAmountQ32 price spread ≤ price := by
  unfold spreadAmountQ32
  apply Nat.le_trans (Nat.min_le_left _ _)
  apply ceilDiv_le_of_le_mul (by decide)
  calc price * spread ≤ price * (10000 * 2 ^ 32) := Nat.mul_le_mul_left _ hs
    _ = price * (2 ^ 32 * 10000) := by rw [Nat.mul_comm 10000]

/-- A buyer never pays less than the price the spread is applied to. -/
theorem applySpreadQ32_buyer {price spread : Nat} {size : Int} {sat : Bool} {r : Nat}
    (hp : price ≤ U64_MAX) (hs : 0 < size) (h : applySpreadQ32 price spread size sat = .ok r) :
    price ≤ r := by
  unfold applySpreadQ32 at h
  cases sat <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] at h
  · split_ifs at h; cases h; omega
  · cases h; exact le_min (Nat.le_add_right _ _) hp

/-- A seller never receives more than the price the spread is applied to (when it is at least
    1), and always at least 1. -/
theorem applySpreadQ32_seller {price spread : Nat} {size : Int} {sat : Bool} {r : Nat}
    (hp : 1 ≤ price) (hs : size ≤ 0) (h : applySpreadQ32 price spread size sat = .ok r) :
    1 ≤ r ∧ r ≤ price := by
  unfold applySpreadQ32 at h
  have hn : ¬ (0 < size) := by omega
  cases sat <;> simp only [hn, ite_false, Bool.false_eq_true, ite_true] at h
  · split_ifs at h; cases h; exact ⟨Nat.le_max_right _ _, max_le (Nat.sub_le _ _) hp⟩
  · cases h; exact ⟨Nat.le_max_right _ _, max_le (Nat.sub_le _ _) hp⟩

/-- The saturating mode always answers. -/
theorem applySpreadQ32_sat_ok (price spread : Nat) (size : Int) :
    ∃ r, applySpreadQ32 price spread size true = .ok r := by
  unfold applySpreadQ32
  by_cases hs : 0 < size
  · simp only [hs, ite_true]; exact ⟨_, rfl⟩
  · simp only [hs, ite_true, ite_false]; exact ⟨_, rfl⟩

/-- A buyer's price moves by exactly the spread amount (checked mode) or saturates at
    `u64::MAX`. -/
theorem applySpreadQ32_buyer_eq {price spread : Nat} {size : Int} {sat : Bool} {r : Nat}
    (hs : 0 < size) (h : applySpreadQ32 price spread size sat = .ok r) :
    r = min (price + spreadAmountQ32 price spread) U64_MAX := by
  unfold applySpreadQ32 at h
  cases sat <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] at h
  · split_ifs at h with h1; cases h; exact (Nat.min_eq_left h1).symm
  · cases h; rfl

/-- A seller's price moves by exactly the spread amount and is floored at 1 (the checked mode
    refuses an amount above the price). -/
theorem applySpreadQ32_seller_eq {price spread : Nat} {size : Int} {sat : Bool} {r : Nat}
    (hs : size ≤ 0) (h : applySpreadQ32 price spread size sat = .ok r) :
    r = max (price - spreadAmountQ32 price spread) 1 := by
  unfold applySpreadQ32 at h
  have hn : ¬ (0 < size) := by omega
  cases sat <;> simp only [hn, ite_false, Bool.false_eq_true, ite_true] at h
  · split_ifs at h; cases h; rfl
  · cases h; rfl

/-! ## Premium -/

/-- The premium adjustment of a buy rounds up: `-⌊-P / 2³²⌋ = ⌈P / 2³²⌉`. -/
theorem premium_buy_rounds_up (P : Int) :
    P ≤ -((-P) / 2 ^ 32) * 2 ^ 32 ∧ -((-P) / 2 ^ 32) * 2 ^ 32 < P + 2 ^ 32 := by
  omega

/-- The premium adjustment of a sell (or a zero size) rounds down: `⌊P / 2³²⌋`. -/
theorem premium_sell_rounds_down (P : Int) :
    P / 2 ^ 32 * 2 ^ 32 ≤ P ∧ P < P / 2 ^ 32 * 2 ^ 32 + 2 ^ 32 := by
  omega

/-- A buyer's premium-moved price is at least the exact `price · (1 + premium / 2³²)`, unless it
    is capped at `u64::MAX` (both modes). -/
theorem applyPremiumQ32_buy {price : Nat} {prem size : Int} {sat : Bool} {mark : Nat}
    (hs : 0 < size) (h : applyPremiumQ32 price prem size sat = .ok mark) :
    (price : Int) * 2 ^ 32 + price * prem ≤ (mark : Int) * 2 ^ 32 ∨ mark = U64_MAX := by
  unfold applyPremiumQ32 at h
  unfold U64_MAX at *
  cases sat <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] at h
  · split_ifs at h; cases h; omega
  · cases h; omega

/-- A seller's premium-moved price is at most the exact `price · (1 + premium / 2³²)`, unless it
    is floored at 1 (both modes). -/
theorem applyPremiumQ32_sell {price : Nat} {prem size : Int} {sat : Bool} {mark : Nat}
    (hs : ¬ 0 < size) (h : applyPremiumQ32 price prem size sat = .ok mark) :
    (mark : Int) * 2 ^ 32 ≤ (price : Int) * 2 ^ 32 + price * prem ∨ mark = 1 := by
  unfold applyPremiumQ32 at h
  unfold U64_MAX at *
  cases sat <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] at h
  · split_ifs at h; cases h; omega
  · cases h; omega

/-- The saturating premium step always answers. -/
theorem applyPremiumQ32_sat_ok (price : Nat) (prem size : Int) :
    ∃ mark, applyPremiumQ32 price prem size true = .ok mark := ⟨_, rfl⟩

theorem range_aux (r : Int) (sat : Bool) (mark : Nat)
    (h : (if sat then .ok (max 1 (min r (U64_MAX : Int))).toNat
      else if (U64_MAX : Int) < r then .error OVERFLOW else .ok (max r 1).toNat :
        Except Nat Nat) = .ok mark) :
    1 ≤ mark ∧ mark ≤ U64_MAX := by
  unfold U64_MAX at *
  cases sat
  · simp only [Bool.false_eq_true, ite_false] at h
    split_ifs at h with h1
    cases h
    omega
  · simp only [ite_true] at h
    cases h
    omega

/-- A premium-moved price is in `[1, u64::MAX]`. -/
theorem applyPremiumQ32_range {price : Nat} {prem size : Int} {sat : Bool} {mark : Nat}
    (h : applyPremiumQ32 price prem size sat = .ok mark) : 1 ≤ mark ∧ mark ≤ U64_MAX :=
  range_aux _ sat mark h

/-! ## Premium step -/

/-- The premium step moves toward the target and never past it (target above). -/
theorem smoothedPremium_up {prev target : Int} (h : prev ≤ target) :
    ∃ n, smoothedPremium prev target = .ok n ∧ prev ≤ n ∧ n ≤ target := by
  refine ⟨_, rfl, ?_, ?_⟩
  · have : 0 ≤ (target - prev).tdiv 4 := Int.tdiv_nonneg (by omega) (by decide)
    omega
  · have h1 : (target - prev).tdiv 4 = (target - prev) / 4 :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    rw [h1]; omega

/-- The premium step moves toward the target and never past it (target below). -/
theorem smoothedPremium_down {prev target : Int} (h : target ≤ prev) :
    ∃ n, smoothedPremium prev target = .ok n ∧ target ≤ n ∧ n ≤ prev := by
  refine ⟨_, rfl, ?_, ?_⟩
  · have h1 : (target - prev).tdiv 4 = -((prev - target) / 4) := by
      rw [show target - prev = -(prev - target) by omega, Int.neg_tdiv,
        Int.tdiv_eq_ediv_of_nonneg (by omega)]
    rw [h1]; omega
  · have h1 : (target - prev).tdiv 4 = -((prev - target) / 4) := by
      rw [show target - prev = -(prev - target) by omega, Int.neg_tdiv,
        Int.tdiv_eq_ediv_of_nonneg (by omega)]
    rw [h1]; omega

/-- The step is a quarter of the distance, rounded toward zero. -/
theorem smoothedPremium_step (prev target : Int) :
    ∃ n, smoothedPremium prev target = .ok n ∧ (n - prev).natAbs = (target - prev).natAbs / 4 := by
  refine ⟨_, rfl, ?_⟩
  rw [show prev + (target - prev).tdiv 4 - prev = (target - prev).tdiv 4 by omega,
    Int.natAbs_tdiv]
  rfl

end RealSpec.QuoteM
