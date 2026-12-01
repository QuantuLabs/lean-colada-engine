/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import ColadaEngine.Spec.Secure

/-!
# Properties of the secure reference specification

Proofs about the secure reference specification (`ColadaEngine/Spec/Secure.lean`).

Rust source: `math.rs` under `colada-engine/src` at commit 5a45cbd, as `ColadaEngine.Spec.Secure`
gives it.
-/

namespace ColadaEngine.Secure

/-- A frozen step never moves the reference or its timestamps. -/
theorem referenceStepAt_frozen (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) :
    referenceStepAt rate r p slot unix .frozen = r := by
  simp [referenceStepAt]

/-- The allowed movement of one step is at most 1 % of the reference, whatever the elapsed time. -/
theorem delta_cap (ref num : Nat) (h : num ≤ STEP_CAP_BPS * HOUR_MS) :
    ref * num / (10000 * HOUR_MS) * 100 ≤ ref := by
  have : ref * num ≤ ref * (STEP_CAP_BPS * HOUR_MS) := Nat.mul_le_mul_left ref h
  simp only [STEP_CAP_BPS, HOUR_MS] at *
  omega

/-- The bounds a step's result satisfies, for each of its three outcomes. -/
def StepOk (ref pq x : Nat) : Prop :=
  x * 100 ≤ ref * 101 ∧ ref * 99 ≤ x * 100 ∧ min ref pq ≤ x ∧ x ≤ max ref pq ∧ x ≤ P_MAX_Q32

/-- Each of the three outcomes of a step (keep, jump to the price, clamp toward it) satisfies
    `StepOk`. -/
theorem stepOk_cases (ref d pq : Nat) (hd : d * 100 ≤ ref) (hr : ref ≤ P_MAX_Q32)
    (hp : pq ≤ P_MAX_Q32) :
    StepOk ref pq ref ∧ (ref - d ≤ pq → pq ≤ min (ref + d) P_MAX_Q32 → StepOk ref pq pq) ∧
      StepOk ref pq (clampNat pq (ref - d) (min (ref + d) P_MAX_Q32)) := by
  unfold StepOk clampNat
  simp only [Nat.min_def, Nat.max_def]
  refine ⟨?_, ?_, ?_⟩
  · repeat' split
    all_goals omega
  · intro h1 h2
    revert h2
    repeat' split
    all_goals omega
  · repeat' split
    all_goals omega

/-- One reference step (math.rs:554), for every rate, elapsed time, mode and oracle price: the
    reference moves by at most 1 % of itself, only toward the oracle price and never past it, stays
    at most `P_MAX_Q32`, and its slot and unix time never go backwards. No print can drag the
    breaker reference further than 1 % per step. Hypotheses: `r.refQ32 ≤ P_MAX_Q32` (every reference
    this function writes satisfies it, and above it the Rust `clamp` would panic) and `p` is a
    `u64`. -/
theorem referenceStepAt_props (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int)
    (mode : StepMode) (hr : r.refQ32 ≤ P_MAX_Q32) (hp : p ≤ 2 ^ 64 - 1) :
    StepOk r.refQ32 (p * 2 ^ 32) (referenceStepAt rate r p slot unix mode).refQ32 ∧
    r.slot ≤ (referenceStepAt rate r p slot unix mode).slot ∧
    r.unix ≤ (referenceStepAt rate r p slot unix mode).unix ∧
    (referenceStepAt rate r p slot unix mode).lifted = r.lifted := by
  have hP : P_MAX_Q32 = (2 ^ 64 - 1) * 2 ^ 32 := rfl
  have hpq : p * 2 ^ 32 ≤ P_MAX_Q32 := by omega
  unfold referenceStepAt
  by_cases hf : mode = .frozen
  · simp only [hf, ite_true]
    exact ⟨(stepOk_cases r.refQ32 0 _ (by omega) hr hpq).1, Nat.le_refl _, Int.le_refl _, trivial⟩
  · simp only [hf, ite_false]
    generalize hnum : min (rate * min ((max (max I64_MIN
        (min I64_MAX (unix - r.unix))) 0).toNat * 1000)
      ((slot - r.slot) * SLOT_MS)) (STEP_CAP_BPS * HOUR_MS) = num
    have hn : num ≤ STEP_CAP_BPS * HOUR_MS := by rw [← hnum]; exact Nat.min_le_right ..
    have dc := delta_cap r.refQ32 num hn
    generalize r.refQ32 * num / (10000 * HOUR_MS) = d at dc ⊢
    have c := stepOk_cases r.refQ32 d (p * 2 ^ 32) dc hr hpq
    have m1 : r.slot ≤ max r.slot slot := Nat.le_max_left ..
    have m2 : r.unix ≤ max r.unix unix := Int.le_max_left ..
    split
    · rename_i h; exact ⟨c.2.1 h.1 h.2, m1, m2, rfl⟩
    · split
      · exact ⟨c.1, Nat.le_refl _, Int.le_refl _, rfl⟩
      · exact ⟨c.2.2, m1, m2, rfl⟩

/-- `secure_fill` and `checked_secure_fill` agree whenever the checked one succeeds (settles the
    equality half of `secure_fill_checked_directional_rounding_bounds` for every value). -/
theorem fill_eq_checked (x p refQ32 : Nat) (buy : Bool) (v : Nat)
    (h : checkedFill x p refQ32 buy = .ok v) : fill x p refQ32 buy = v := by
  unfold checkedFill at h; unfold fill
  cases buy <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;>
    (repeat' split at h) <;> (try cases h) <;> (repeat' split) <;> first | rfl | omega


/-! ## Rounding helpers (generic, positive divisors) -/

theorem ceilDiv_le_iff {a b k : Nat} (hb : 0 < b) : ceilDiv a b ≤ k ↔ a ≤ k * b := by
  unfold ceilDiv
  constructor
  · intro h
    have h2 : ¬ (k + 1 ≤ (a + b - 1) / b) := by omega
    rw [Nat.le_div_iff_mul_le hb, Nat.succ_mul] at h2
    omega
  · intro h
    have : ¬ (k + 1 ≤ (a + b - 1) / b) := by
      rw [Nat.le_div_iff_mul_le hb, Nat.succ_mul]; omega
    omega

theorem le_ceilDiv_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b :=
  (ceilDiv_le_iff hb).1 (Nat.le_refl _)

theorem ceilDiv_ceilDiv {a b c : Nat} (hb : 0 < b) (hc : 0 < c) :
    ceilDiv (ceilDiv a b) c = ceilDiv a (b * c) := by
  have hbc : 0 < b * c := Nat.mul_pos hb hc
  have key : ∀ k, ceilDiv (ceilDiv a b) c ≤ k ↔ ceilDiv a (b * c) ≤ k := by
    intro k
    rw [ceilDiv_le_iff hc, ceilDiv_le_iff hb, ceilDiv_le_iff hbc, Nat.mul_assoc, Nat.mul_comm c b]
  exact Nat.le_antisymm ((key _).2 (Nat.le_refl _)) ((key _).1 (Nat.le_refl _))

theorem ceilDiv_mono {a a' b : Nat} (h : a ≤ a') : ceilDiv a b ≤ ceilDiv a' b := by
  unfold ceilDiv; exact Nat.div_le_div_right (by omega)

theorem ceilDiv_max {a a' b : Nat} : ceilDiv (max a a') b = max (ceilDiv a b) (ceilDiv a' b) := by
  rcases Nat.le_total a a' with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (ceilDiv_mono h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (ceilDiv_mono h)]

theorem div_min {a a' b : Nat} : min a a' / b = min (a / b) (a' / b) := by
  rcases Nat.le_total a a' with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.div_le_div_right h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.div_le_div_right h)]


/-! ## Secure fill: exact closed forms -/

/-- The exact buy fill price: the larger of the oracle-or-reference price `s / 2^32` and the
    quote rescaled to it `s·x / (p·2^32)`, each rounded up once. -/
def buyValue (x p refQ32 : Nat) : Nat :=
  max (ceilDiv (max (p * 2 ^ 32) refQ32) (2 ^ 32))
    (ceilDiv (max (p * 2 ^ 32) refQ32 * x) (max p 1 * 2 ^ 32))

/-- The exact sell fill price before the floor of 1: the smaller of the oracle-or-reference
    price `s / 2^32` and the quote rescaled to it `s·x / (p·2^32)`, each rounded down once. -/
def sellValue (x p refQ32 : Nat) : Nat :=
  min (min (p * 2 ^ 32) refQ32 / 2 ^ 32)
    (min (p * 2 ^ 32) refQ32 * x / (max p 1 * 2 ^ 32))

theorem ite_lt_max (s q : Nat) : (if s < q then q else s) = max s q := by
  rw [Nat.max_def]; split <;> split <;> omega

theorem ite_lt_min (s q : Nat) : (if q < s then q else s) = min q s := by
  rw [Nat.min_def]; split <;> split <;> omega

theorem buy_round_once (x p refQ32 : Nat) :
    ceilDiv (if max (p * 2 ^ 32) refQ32 < ceilDiv (max (p * 2 ^ 32) refQ32 * x) (max p 1)
      then ceilDiv (max (p * 2 ^ 32) refQ32 * x) (max p 1) else max (p * 2 ^ 32) refQ32) (2 ^ 32)
      = buyValue x p refQ32 := by
  rw [ite_lt_max, ceilDiv_max, ceilDiv_ceilDiv (by omega) (by decide)]
  rfl

theorem sell_round_once (x p refQ32 : Nat) :
    (if min (p * 2 ^ 32) refQ32 * x / max p 1 < min (p * 2 ^ 32) refQ32
      then min (p * 2 ^ 32) refQ32 * x / max p 1 else min (p * 2 ^ 32) refQ32) / 2 ^ 32
      = sellValue x p refQ32 := by
  rw [ite_lt_min, div_min, Nat.div_div_eq_div_mul, Nat.min_comm]
  rfl

/-- Exact closed form of a checked buy (math.rs:612): the double rounding of the Rust (first by
    `p`, then by `2^32`) loses nothing against a single upward rounding, and the only failures are
    a 256-bit product overflow and a fill price above `u64::MAX`. Settles the exact-value half of
    `secure_fill_checked_directional_rounding_bounds_*` (buy) for every input. -/
theorem checkedFill_buy_closed (x p refQ32 : Nat) :
    checkedFill x p refQ32 true =
      if U256_MAX < max (p * 2 ^ 32) refQ32 * x then .error .u256Overflow
      else if U64_MAX < buyValue x p refQ32 then .error .invalidNarrowing
      else .ok (buyValue x p refQ32) := by
  unfold checkedFill
  simp only [ite_true, buy_round_once]

/-- Exact closed form of a checked sell (math.rs:612), floored at 1 atom. -/
theorem checkedFill_sell_closed (x p refQ32 : Nat) :
    checkedFill x p refQ32 false =
      if U256_MAX < min (p * 2 ^ 32) refQ32 * x then .error .u256Overflow
      else if U64_MAX < sellValue x p refQ32 then .error .invalidNarrowing
      else .ok (max (sellValue x p refQ32) 1) := by
  unfold checkedFill
  simp only [Bool.false_eq_true, ite_false, sell_round_once]

/-- Exact closed form of the saturating buy (math.rs:589). -/
theorem fill_buy_closed (x p refQ32 : Nat) :
    fill x p refQ32 true =
      if U256_MAX < max (p * 2 ^ 32) refQ32 * x then U64_MAX
      else if U64_MAX < buyValue x p refQ32 then U64_MAX else buyValue x p refQ32 := by
  unfold fill
  simp only [ite_true, buy_round_once]

/-- Exact closed form of the saturating sell (math.rs:589). -/
theorem fill_sell_closed (x p refQ32 : Nat) :
    fill x p refQ32 false =
      if U256_MAX < min (p * 2 ^ 32) refQ32 * x then 1
      else max (if U64_MAX < sellValue x p refQ32 then U64_MAX else sellValue x p refQ32) 1 := by
  unfold fill
  simp only [Bool.false_eq_true, ite_false, sell_round_once]


/-! ## Secure fill: never better for the trader -/

theorem q32_pos : 0 < 2 ^ 32 := by decide

/-- A successful checked buy pays exactly `buyValue`. -/
theorem checkedFill_buy_ok {x p refQ32 v : Nat} (h : checkedFill x p refQ32 true = .ok v) :
    v = buyValue x p refQ32 ∧ v ≤ U64_MAX := by
  rw [checkedFill_buy_closed] at h
  by_cases h1 : U256_MAX < max (p * 2 ^ 32) refQ32 * x
  · simp [h1] at h
  · by_cases h2 : U64_MAX < buyValue x p refQ32
    · simp [h1, h2] at h
    · simp only [h1, h2, ite_false, Except.ok.injEq] at h
      exact ⟨h.symm, by omega⟩

/-- A successful checked sell receives exactly `max sellValue 1`. -/
theorem checkedFill_sell_ok {x p refQ32 v : Nat} (h : checkedFill x p refQ32 false = .ok v) :
    v = max (sellValue x p refQ32) 1 ∧ sellValue x p refQ32 ≤ U64_MAX := by
  rw [checkedFill_sell_closed] at h
  by_cases h1 : U256_MAX < min (p * 2 ^ 32) refQ32 * x
  · simp [h1] at h
  · by_cases h2 : U64_MAX < sellValue x p refQ32
    · simp [h1, h2] at h
    · simp only [h1, h2, ite_false, Except.ok.injEq] at h
      exact ⟨h.symm, by omega⟩

/-- The buy value is at least the oracle price, at least the reference, and at least the quote
    rescaled from the oracle to the worse of the two (in Q32 cross-multiplied form). -/
theorem buyValue_bounds (x p refQ32 : Nat) :
    p ≤ buyValue x p refQ32 ∧ refQ32 ≤ buyValue x p refQ32 * 2 ^ 32 ∧
      max (p * 2 ^ 32) refQ32 * x ≤ buyValue x p refQ32 * (max p 1 * 2 ^ 32) := by
  have hpd : 0 < max p 1 * 2 ^ 32 := Nat.mul_pos (by omega) q32_pos
  have a := le_ceilDiv_mul (a := max (p * 2 ^ 32) refQ32) q32_pos
  have b := le_ceilDiv_mul (a := max (p * 2 ^ 32) refQ32 * x) hpd
  have m1 := Nat.le_max_left (ceilDiv (max (p * 2 ^ 32) refQ32) (2 ^ 32))
    (ceilDiv (max (p * 2 ^ 32) refQ32 * x) (max p 1 * 2 ^ 32))
  have m2 := Nat.le_max_right (ceilDiv (max (p * 2 ^ 32) refQ32) (2 ^ 32))
    (ceilDiv (max (p * 2 ^ 32) refQ32 * x) (max p 1 * 2 ^ 32))
  unfold buyValue
  generalize ceilDiv (max (p * 2 ^ 32) refQ32) (2 ^ 32) = c1 at a m1 m2 ⊢
  generalize ceilDiv (max (p * 2 ^ 32) refQ32 * x) (max p 1 * 2 ^ 32) = c2 at b m1 m2 ⊢
  generalize max c1 c2 = v at m1 m2 ⊢
  have hs1 := Nat.le_max_left (p * 2 ^ 32) refQ32
  have hs2 := Nat.le_max_right (p * 2 ^ 32) refQ32
  have e1 : c1 * 2 ^ 32 ≤ v * 2 ^ 32 := Nat.mul_le_mul_right _ m1
  have e2 : c2 * (max p 1 * 2 ^ 32) ≤ v * (max p 1 * 2 ^ 32) := Nat.mul_le_mul_right _ m2
  refine ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans hs1 (Nat.le_trans a e1)) q32_pos,
    Nat.le_trans hs2 (Nat.le_trans a e1), Nat.le_trans b e2⟩

/-- `buyValue` is the cheapest price meeting both bounds: any price `w` that covers the oracle and
    the reference and the rescaled quote is at least `buyValue` (the rounding is up by less than one
    atom, never more). -/
theorem buyValue_least (x p refQ32 w : Nat) (h1 : max (p * 2 ^ 32) refQ32 ≤ w * 2 ^ 32)
    (h2 : max (p * 2 ^ 32) refQ32 * x ≤ w * (max p 1 * 2 ^ 32)) : buyValue x p refQ32 ≤ w := by
  have hpd : 0 < max p 1 * 2 ^ 32 := Nat.mul_pos (by omega) q32_pos
  exact Nat.max_le.2 ⟨(ceilDiv_le_iff q32_pos).2 h1, (ceilDiv_le_iff hpd).2 h2⟩

/-- A successful secure buy never pays less than the oracle price `p`, the reference `ref/2^32`,
    or the quote `x` (for a nonzero oracle price), and pays at least the quote rescaled to the worse
    of oracle and reference: the trader can never buy below either price. `0 < p` is only needed
    for `x ≤ v` (with `p = 0` the Rust divides by `max p 1`). -/
theorem checkedFill_buy {x p refQ32 v : Nat} (h : checkedFill x p refQ32 true = .ok v) :
    p ≤ v ∧ refQ32 ≤ v * 2 ^ 32 ∧ max (p * 2 ^ 32) refQ32 * x ≤ v * (max p 1 * 2 ^ 32) ∧
      (0 < p → x ≤ v) := by
  obtain ⟨rfl, -⟩ := checkedFill_buy_ok h
  obtain ⟨b1, b2, b3⟩ := buyValue_bounds x p refQ32
  refine ⟨b1, b2, b3, fun hp => ?_⟩
  have hm : max p 1 = p := by omega
  rw [hm] at b3
  have hs : p * 2 ^ 32 * x ≤ max (p * 2 ^ 32) refQ32 * x :=
    Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h3 := Nat.le_trans hs b3
  rw [Nat.mul_comm (p * 2 ^ 32) x] at h3
  exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos hp q32_pos)

/-- The sell value is at most the oracle price, at most the reference, and at most the quote
    rescaled from the oracle to the worse of the two. -/
theorem sellValue_bounds (x p refQ32 : Nat) :
    sellValue x p refQ32 * 2 ^ 32 ≤ min (p * 2 ^ 32) refQ32 ∧
      sellValue x p refQ32 * (max p 1 * 2 ^ 32) ≤ min (p * 2 ^ 32) refQ32 * x := by
  have hpd : 0 < max p 1 * 2 ^ 32 := Nat.mul_pos (by omega) q32_pos
  unfold sellValue
  constructor
  · exact (Nat.le_div_iff_mul_le q32_pos).1 (Nat.min_le_left _ _)
  · exact (Nat.le_div_iff_mul_le hpd).1 (Nat.min_le_right _ _)

/-- `sellValue` is the best price meeting both bounds. -/
theorem sellValue_greatest (x p refQ32 w : Nat) (h1 : w * 2 ^ 32 ≤ min (p * 2 ^ 32) refQ32)
    (h2 : w * (max p 1 * 2 ^ 32) ≤ min (p * 2 ^ 32) refQ32 * x) : w ≤ sellValue x p refQ32 := by
  have hpd : 0 < max p 1 * 2 ^ 32 := Nat.mul_pos (by omega) q32_pos
  exact Nat.le_min.2 ⟨(Nat.le_div_iff_mul_le q32_pos).2 h1, (Nat.le_div_iff_mul_le hpd).2 h2⟩

/-- A successful secure sell always pays at least one atom, and apart from that one-atom floor
    never receives more than the oracle price `p`, the reference `ref/2^32`, the quote `x`, or the
    quote rescaled to the worse of oracle and reference: the trader can never sell above either
    price. -/
theorem checkedFill_sell {x p refQ32 v : Nat} (h : checkedFill x p refQ32 false = .ok v) :
    1 ≤ v ∧ (v = 1 ∨ (v ≤ p ∧ v * 2 ^ 32 ≤ refQ32 ∧ v ≤ x ∧
      v * (max p 1 * 2 ^ 32) ≤ min (p * 2 ^ 32) refQ32 * x)) := by
  obtain ⟨rfl, -⟩ := checkedFill_sell_ok h
  obtain ⟨b1, b2⟩ := sellValue_bounds x p refQ32
  refine ⟨Nat.le_max_right _ _, ?_⟩
  generalize hw : sellValue x p refQ32 = w at b1 b2
  by_cases hw1 : w ≤ 1
  · left; omega
  · right
    have hm : max w 1 = w := by omega
    rw [hm]
    have hpos : 0 < p := by
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · subst h0; simp at b1; omega
      · exact h0
    have hpm : max p 1 = p := by omega
    have c1 : w * 2 ^ 32 ≤ p * 2 ^ 32 := Nat.le_trans b1 (Nat.min_le_left _ _)
    have c3 : min (p * 2 ^ 32) refQ32 * x ≤ p * 2 ^ 32 * x :=
      Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    rw [hpm] at b2
    have c4 := Nat.le_trans b2 c3
    rw [Nat.mul_comm (p * 2 ^ 32) x] at c4
    exact ⟨Nat.le_of_mul_le_mul_right c1 q32_pos, Nat.le_trans b1 (Nat.min_le_right _ _),
      Nat.le_of_mul_le_mul_right c4 (Nat.mul_pos hpos q32_pos), by rw [hpm]; exact b2⟩


/-! ## Secure fill: saturation is exactly the checked failure -/

/-- Whenever the checked buy fails, the saturating buy charges `u64::MAX`: a failure can never
    turn into a cheap buy. -/
theorem checkedFill_buy_error {x p refQ32 : Nat} {e : MathError}
    (h : checkedFill x p refQ32 true = .error e) : fill x p refQ32 true = U64_MAX := by
  rw [checkedFill_buy_closed] at h
  rw [fill_buy_closed]
  by_cases h1 : U256_MAX < max (p * 2 ^ 32) refQ32 * x
  · simp only [h1, ite_true]
  · by_cases h2 : U64_MAX < buyValue x p refQ32
    · simp only [h1, h2, ite_true, ite_false]
    · simp [h1, h2] at h

/-- Whenever the checked sell fails, the saturating sell pays 1 atom (product overflow) or
    `u64::MAX` (narrowing); the second needs a price above `u64::MAX` and never happens for a
    `u64` price (`checkedFill_sell_in_range`). -/
theorem checkedFill_sell_error {x p refQ32 : Nat} {e : MathError}
    (h : checkedFill x p refQ32 false = .error e) :
    fill x p refQ32 false = 1 ∨ fill x p refQ32 false = U64_MAX := by
  rw [checkedFill_sell_closed] at h
  rw [fill_sell_closed]
  by_cases h1 : U256_MAX < min (p * 2 ^ 32) refQ32 * x
  · simp only [h1, ite_true, true_or]
  · by_cases h2 : U64_MAX < sellValue x p refQ32
    · simp only [h1, h2, ite_true, ite_false]; right; unfold U64_MAX; omega
    · simp [h1, h2] at h

theorem u64_q32_le_pmax {p : Nat} (hp : p ≤ U64_MAX) : p * 2 ^ 32 ≤ P_MAX_Q32 :=
  Nat.mul_le_mul_right _ hp

theorem pmax_le_u128 : P_MAX_Q32 ≤ U128_MAX := by decide

theorem prod_fits {s x : Nat} (hs : s ≤ U128_MAX) (hx : x ≤ U64_MAX) : ¬ U256_MAX < s * x := by
  have h1 : s * x ≤ U128_MAX * U64_MAX := Nat.mul_le_mul hs hx
  have h2 : U128_MAX * U64_MAX ≤ U256_MAX := by decide
  exact Nat.not_lt.2 (Nat.le_trans h1 h2)

/-- For the Rust argument types (`x`, `p : u64`, `ref : u128`) the checked buy never overflows
    256 bits: it fails exactly when the true fill price exceeds `u64::MAX`, with `InvalidNarrowing`,
    and the saturating buy is the true price capped at `u64::MAX`. The 256-bit product branch of
    `secure_fill` (return `u64::MAX`) is unreachable. -/
theorem checkedFill_buy_in_range {x p refQ32 : Nat} (hx : x ≤ U64_MAX) (hp : p ≤ U64_MAX)
    (hr : refQ32 ≤ U128_MAX) :
    checkedFill x p refQ32 true =
      (if U64_MAX < buyValue x p refQ32 then .error .invalidNarrowing
          else .ok (buyValue x p refQ32)) ∧
    fill x p refQ32 true = min (buyValue x p refQ32) U64_MAX := by
  have hs : max (p * 2 ^ 32) refQ32 ≤ U128_MAX :=
    Nat.max_le.2 ⟨Nat.le_trans (u64_q32_le_pmax hp) pmax_le_u128, hr⟩
  have hf := prod_fits hs hx
  rw [checkedFill_buy_closed, fill_buy_closed]
  simp only [hf, ite_false]
  refine ⟨trivial, ?_⟩
  rw [Nat.min_def]; split <;> split <;> omega

/-- For the Rust argument types the checked sell never fails, so it always equals the saturating
    sell; both saturation branches of `secure_fill` on a sell (1 on a product overflow, `u64::MAX`
    on narrowing) are unreachable. -/
theorem checkedFill_sell_in_range {x p refQ32 : Nat} (hx : x ≤ U64_MAX) (hp : p ≤ U64_MAX) :
    checkedFill x p refQ32 false = .ok (max (sellValue x p refQ32) 1) ∧
    fill x p refQ32 false = max (sellValue x p refQ32) 1 := by
  have hpq := Nat.le_trans (u64_q32_le_pmax hp) pmax_le_u128
  have hs : min (p * 2 ^ 32) refQ32 ≤ U128_MAX := Nat.le_trans (Nat.min_le_left _ _) hpq
  have hf := prod_fits hs hx
  have b := (sellValue_bounds x p refQ32).1
  have c : sellValue x p refQ32 * 2 ^ 32 ≤ p * 2 ^ 32 := Nat.le_trans b (Nat.min_le_left _ _)
  have hv : ¬ U64_MAX < sellValue x p refQ32 :=
    Nat.not_lt.2 (Nat.le_trans (Nat.le_of_mul_le_mul_right c q32_pos) hp)
  rw [checkedFill_sell_closed, fill_sell_closed]
  simp only [hf, hv, ite_false]
  exact ⟨trivial, trivial⟩


/-! ## The open breaker -/

/-- `|a - ref|` as the Rust's `u128::abs_diff`. -/
theorem band_iff (a ref : Nat) :
    (if a ≤ ref then ref - a else a - ref) * 10000 ≤ 500 * ref ↔
      ref * 9500 ≤ a * 10000 ∧ a * 10000 ≤ ref * 10500 := by
  split <;> omega

/-- The breaker (math.rs:625, both sides guarded) allows an open exactly when the oracle price is
    within 5 % of the reference on either side, whatever the trade direction: `0.95·ref ≤ p·2^32 ≤
    1.05·ref`. Settles `confidence_rounding_matches_symmetric_breaker_band_*` (its breaker half)
    for every price and reference, not only integral references `20k` with `k ≤ 32`. -/
theorem breakerAllowsOpen_iff (p refQ32 : Nat) (buy : Bool) :
    breakerAllowsOpen p refQ32 buy = true ↔
      refQ32 * 9500 ≤ p * 2 ^ 32 * 10000 ∧ p * 2 ^ 32 * 10000 ≤ refQ32 * 10500 := by
  unfold breakerAllowsOpen breakerAllowsOpenSides BREAKER_BOTH_SIDES BREAKER_BPS
  simp only [Bool.not_true, Bool.false_and, Bool.or_false, decide_eq_true_eq]
  exact band_iff _ _

theorem band_mono (a b ref : Nat)
    (hd : (if b ≤ ref then ref - b else b - ref) ≤ (if a ≤ ref then ref - a else a - ref))
    (h : ref * 9500 ≤ a * 10000 ∧ a * 10000 ≤ ref * 10500) :
    ref * 9500 ≤ b * 10000 ∧ b * 10000 ≤ ref * 10500 :=
  (band_iff b ref).1 (Nat.le_trans (Nat.mul_le_mul_right _ hd) ((band_iff a ref).2 h))

/-- A price closer to the reference than an allowed one is allowed too: if an open at `p` passes
    the breaker, so does an open at any price `p'` whose distance to the reference is no larger. -/
theorem breakerAllowsOpen_mono {p p' refQ32 : Nat} {buy buy' : Bool}
    (hd : (if p' * 2 ^ 32 ≤ refQ32 then refQ32 - p' * 2 ^ 32 else p' * 2 ^ 32 - refQ32) ≤
      (if p * 2 ^ 32 ≤ refQ32 then refQ32 - p * 2 ^ 32 else p * 2 ^ 32 - refQ32))
    (h : breakerAllowsOpen p refQ32 buy = true) : breakerAllowsOpen p' refQ32 buy' = true := by
  rw [breakerAllowsOpen_iff] at h ⊢
  exact band_mono _ _ _ hd h

theorem dist_between (a b ref : Nat) (hb : (a ≤ b ∧ b ≤ ref) ∨ (ref ≤ b ∧ b ≤ a)) :
    (if b ≤ ref then ref - b else b - ref) ≤ (if a ≤ ref then ref - a else a - ref) := by
  split <;> split <;> omega

/-- Moving the price toward the reference never trips the breaker: if `p` passes and `p'` lies
    between `p` and the reference, `p'` passes. -/
theorem breakerAllowsOpen_between {p p' refQ32 : Nat} {buy buy' : Bool}
    (hb : (p ≤ p' ∧ p' * 2 ^ 32 ≤ refQ32) ∨ (refQ32 ≤ p' * 2 ^ 32 ∧ p' ≤ p))
    (h : breakerAllowsOpen p refQ32 buy = true) : breakerAllowsOpen p' refQ32 buy' = true := by
  refine breakerAllowsOpen_mono (dist_between _ _ _ ?_) h
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨Nat.mul_le_mul_right _ h1, h2⟩
  · exact .inr ⟨h1, Nat.mul_le_mul_right _ h2⟩

theorem oneSided_core (a ref : Nat) (buy : Bool) :
    (decide ((if a ≤ ref then ref - a else a - ref) * 10000 ≤ 500 * ref) ||
      (!false && !(if buy then decide (a < ref) else decide (ref < a)))) = true ↔
      ((ref * 9500 ≤ a * 10000 ∧ a * 10000 ≤ ref * 10500) ∨
        (if buy then ref ≤ a else a ≤ ref)) := by
  cases buy <;> simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_false, Bool.true_and,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.false_eq_true, ite_true, ite_false,
    Nat.not_lt, band_iff]

/-- In one-sided mode (`both_sides = false`, not the deployed setting) a buy at or above the
    reference and a sell at or below it are always allowed; the 5 % band still applies to the other
    side. -/
theorem breakerOneSided_iff (p refQ32 : Nat) (buy : Bool) :
    breakerAllowsOpenSides p refQ32 buy false = true ↔
      ((refQ32 * 9500 ≤ p * 2 ^ 32 * 10000 ∧ p * 2 ^ 32 * 10000 ≤ refQ32 * 10500) ∨
        (if buy then refQ32 ≤ p * 2 ^ 32 else p * 2 ^ 32 ≤ refQ32)) :=
  oneSided_core (p * 2 ^ 32) refQ32 buy

theorem dist_le (a ref m : Nat) (ha : a ≤ m) (hr : ref ≤ m) :
    (if a ≤ ref then ref - a else a - ref) ≤ m := by
  split <;> omega

/-- For a `u64` price and a reference at most `P_MAX_Q32` (every reference a step writes,
    `referenceStepAt_le_pmax`), none of the three `u128` operations of the breaker overflows:
    the shift `p << 32`, `abs_diff · 10000` and `500 · ref`. The Rust panics (`attempt to multiply
    with overflow`, 954 of the 20,000 differential vectors) only for references beyond what a step
    can produce. -/
theorem breaker_no_overflow {p refQ32 : Nat} (hp : p ≤ U64_MAX) (hr : refQ32 ≤ P_MAX_Q32) :
    p * 2 ^ 32 ≤ U128_MAX ∧
    (if p * 2 ^ 32 ≤ refQ32 then refQ32 - p * 2 ^ 32 else p * 2 ^ 32 - refQ32) * 10000 ≤ U128_MAX ∧
    BREAKER_BPS * refQ32 ≤ U128_MAX := by
  have hpq := u64_q32_le_pmax hp
  have k1 : P_MAX_Q32 * 10000 ≤ U128_MAX := by decide
  have k2 : BREAKER_BPS * P_MAX_Q32 ≤ U128_MAX := by decide
  exact ⟨Nat.le_trans hpq pmax_le_u128,
    Nat.le_trans (Nat.mul_le_mul_right _ (dist_le _ _ _ hpq hr)) k1,
    Nat.le_trans (Nat.mul_le_mul_left _ hr) k2⟩


/-! ## Reference step: bound invariant, exact amount, overflow and panic -/

/-- The step numerator of math.rs:561: rate times elapsed milliseconds (the smaller of wall-clock
    and slot time), capped at 1 % of an hour's worth. -/
def stepNum (rate : Nat) (r : Reference) (slot : Nat) (unix : Int) : Nat :=
  min (rate * min ((max (max I64_MIN (min I64_MAX (unix - r.unix))) 0).toNat * 1000)
    ((slot - r.slot) * SLOT_MS)) (STEP_CAP_BPS * HOUR_MS)

/-- `delta` of math.rs:562: the most the reference may move in this step. -/
def stepDelta (rate : Nat) (r : Reference) (slot : Nat) (unix : Int) : Nat :=
  r.refQ32 * stepNum rate r slot unix / (10000 * HOUR_MS)

/-- The inductive invariant: a step from a reference at most `P_MAX_Q32` with a `u64` price writes
    a reference at most `P_MAX_Q32` again. This is what keeps the Rust's unchecked `u128`
    arithmetic and its `clamp` safe on every later step (`referenceStepAt_no_overflow`,
    `stepPanics_never`). -/
theorem referenceStepAt_le_pmax (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int)
    (mode : StepMode) (hr : r.refQ32 ≤ P_MAX_Q32) (hp : p ≤ U64_MAX) :
    (referenceStepAt rate r p slot unix mode).refQ32 ≤ P_MAX_Q32 :=
  (referenceStepAt_props rate r p slot unix mode hr hp).1.2.2.2.2

/-- The step moves the reference by at most `stepDelta` in either direction (the rate-limited
    amount, itself at most 1 %, `delta_cap`). Hypothesis `r.refQ32 ≤ P_MAX_Q32`: see
    `referenceStepAt_le_pmax`. -/
theorem referenceStepAt_within (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int)
    (mode : StepMode) (hr : r.refQ32 ≤ P_MAX_Q32) :
    r.refQ32 - stepDelta rate r slot unix ≤ (referenceStepAt rate r p slot unix mode).refQ32 ∧
    (referenceStepAt rate r p slot unix mode).refQ32 ≤ r.refQ32 + stepDelta rate r slot unix := by
  unfold referenceStepAt
  by_cases hf : mode = .frozen
  · simp only [hf, ite_true]; omega
  · simp only [hf, ite_false]
    unfold stepDelta stepNum
    generalize r.refQ32 * min (rate * min ((max (max I64_MIN (min I64_MAX (unix - r.unix))) 0).toNat
      * 1000) ((slot - r.slot) * SLOT_MS)) (STEP_CAP_BPS * HOUR_MS) / (10000 * HOUR_MS) = d
    generalize p * 2 ^ 32 = pq
    have m1 := Nat.min_le_left (r.refQ32 + d) P_MAX_Q32
    have m3 : r.refQ32 ≤ min (r.refQ32 + d) P_MAX_Q32 := Nat.le_min.2 ⟨by omega, hr⟩
    generalize min (r.refQ32 + d) P_MAX_Q32 = hi at m1 m3 ⊢
    split
    · dsimp only; omega
    · split
      · omega
      · dsimp only; unfold clampNat; repeat' split
        all_goals omega

/-- Below 30 minutes of elapsed time the 2 %-per-hour rate is exact: the step amount is
    `floor(ref · ms / 180,000,000)` for `ms` elapsed milliseconds (the formula of the Kani harness
    `secure_reference_nonzero_elapsed_rate_and_step_cap_*`, here for every reference and time). -/
theorem delta_rate_exact (ref ms : Nat) (h : RATE_BPS_PER_HOUR * ms ≤ STEP_CAP_BPS * HOUR_MS) :
    ref * min (RATE_BPS_PER_HOUR * ms) (STEP_CAP_BPS * HOUR_MS) / (10000 * HOUR_MS) =
      ref * ms / 180000000 := by
  rw [Nat.min_eq_left h]
  unfold RATE_BPS_PER_HOUR HOUR_MS
  rw [Nat.mul_left_comm, show 10000 * 3600000 = 200 * 180000000 by decide,
    Nat.mul_div_mul_left _ _ (by decide : 0 < 200)]

/-- From 30 minutes on, the 1 % cap binds: the step amount is `floor(ref / 100)`. -/
theorem delta_capped_exact (ref ms : Nat) (h : STEP_CAP_BPS * HOUR_MS ≤ RATE_BPS_PER_HOUR * ms) :
    ref * min (RATE_BPS_PER_HOUR * ms) (STEP_CAP_BPS * HOUR_MS) / (10000 * HOUR_MS) =
        ref / 100 := by
  rw [Nat.min_eq_right h]
  unfold STEP_CAP_BPS HOUR_MS
  rw [show 10000 * 3600000 = 100 * 360000000 by decide,
      show 100 * 3600000 = 1 * 360000000 by decide,
    ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ (by decide : 0 < 360000000), Nat.mul_one]

/-- With a reference at most `P_MAX_Q32` the two `u128` operations of the step that depend on the
    reference, `r.ref_q32 * num` and `r.ref_q32 + delta` (math.rs:562-563), cannot overflow. -/
theorem referenceStepAt_no_overflow (rate : Nat) (r : Reference) (slot : Nat) (unix : Int)
    (hr : r.refQ32 ≤ P_MAX_Q32) :
    r.refQ32 * stepNum rate r slot unix ≤ U128_MAX ∧
        r.refQ32 + stepDelta rate r slot unix ≤ U128_MAX := by
  have hn : stepNum rate r slot unix ≤ STEP_CAP_BPS * HOUR_MS := Nat.min_le_right _ _
  have k1 : P_MAX_Q32 * (STEP_CAP_BPS * HOUR_MS) ≤ U128_MAX := by decide
  have k2 : P_MAX_Q32 + P_MAX_Q32 ≤ U128_MAX := by decide
  have dc := delta_cap r.refQ32 _ hn
  have hd : stepDelta rate r slot unix ≤ r.refQ32 := by unfold stepDelta; omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul hr hn) k1, by omega⟩

/-- The exact condition under which the Rust step panics in `Ord::clamp` (`min > max`): the
    clamp is reached (not frozen, the price outside `[lo, hi]`, not a fresh step with zero
    movement) and `hi < lo`. The specification's `clampNat` returns a value there instead, so the
    specification is the Rust exactly when this does not hold. -/
def stepPanics (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode) : Prop :=
  mode ≠ .frozen ∧
  ¬ (r.refQ32 - stepDelta rate r slot unix ≤ p * 2 ^ 32 ∧
      p * 2 ^ 32 ≤ min (r.refQ32 + stepDelta rate r slot unix) P_MAX_Q32) ∧
  ¬ (stepDelta rate r slot unix = 0 ∧ mode = .fresh) ∧
  min (r.refQ32 + stepDelta rate r slot unix) P_MAX_Q32 < r.refQ32 - stepDelta rate r slot unix

/-- A reference at most `P_MAX_Q32` never makes the step panic. -/
theorem stepPanics_never (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode)
    (hr : r.refQ32 ≤ P_MAX_Q32) : ¬ stepPanics rate r p slot unix mode := by
  intro ⟨_, _, _, h⟩
  rw [Nat.min_def] at h; split at h <;> omega

/-- Above the bound the Rust does panic: when the reference minus the allowed move still exceeds
    `P_MAX_Q32`, the range `[lo, hi]` is empty and every non-frozen step except a zero-move fresh
    one reaches the inverted `clamp` (715 of the 20,000 differential vectors of the earlier
    repository). -/
theorem stepPanics_above (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode)
    (h : P_MAX_Q32 < r.refQ32 - stepDelta rate r slot unix) (hm : mode ≠ .frozen)
    (hz : ¬ (stepDelta rate r slot unix = 0 ∧ mode = .fresh)) : stepPanics rate
        r p slot unix mode := by
  have hhi := Nat.min_le_right (r.refQ32 + stepDelta rate r slot unix) P_MAX_Q32
  refine ⟨hm, ?_, hz, by omega⟩
  intro ⟨h1, h2⟩; omega

/-- A sequence of steps (prices, slots, unix times, modes) applied from a reference. -/
def stepChain (r : Reference) : List (Nat × Nat × Int × StepMode) → Reference
  | [] => r
  | (p, slot, unix, mode) :: rest => stepChain (referenceStep r p slot unix mode) rest

/-- Any sequence of steps at 2 % per hour with `u64` prices from a reference at most
    `P_MAX_Q32` ends at a reference at most `P_MAX_Q32`. A bound on the historical fixed-rate
    model; `stepChain_take_safe` gives, for each reference the sequence reaches, the two
    reference-dependent `u128` operations and the clamp of the next step. -/
theorem stepChain_safe (r : Reference) (l : List (Nat × Nat × Int × StepMode))
    (hr : r.refQ32 ≤ P_MAX_Q32) (hp : ∀ i ∈ l, i.1 ≤ U64_MAX) :
    (stepChain r l).refQ32 ≤ P_MAX_Q32 := by
  induction l generalizing r with
  | nil => exact hr
  | cons i rest ih =>
    obtain ⟨p, slot, unix, mode⟩ := i
    exact ih _ (referenceStepAt_le_pmax _ r p slot unix mode hr (hp _ (List.mem_cons_self ..)))
      (fun j hj => hp j (List.mem_cons_of_mem _ hj))

/-- Along any sequence of steps at 2 % per hour with `u64` prices from a reference at most
    `P_MAX_Q32`, the reference `s` reached after the first `k` steps, for every `k`, is at most
    `P_MAX_Q32`, and a step from `s` on any input keeps `s.refQ32 * num` and `s.refQ32 + delta`
    at most `U128_MAX` and does not reach the inverted `clamp` (`stepPanics`). Historical
    fixed-rate model; the release function's outcome on every input, its rate product included,
    is `RealSpec.SecureStepTotal.stepAtTotal`. -/
theorem stepChain_take_safe (r : Reference) (l : List (Nat × Nat × Int × StepMode))
    (hr : r.refQ32 ≤ P_MAX_Q32) (hp : ∀ i ∈ l, i.1 ≤ U64_MAX) (k : Nat) :
    let s := stepChain r (l.take k)
    s.refQ32 ≤ P_MAX_Q32 ∧ ∀ (p slot : Nat) (unix : Int) (mode : StepMode),
      s.refQ32 * stepNum RATE_BPS_PER_HOUR s slot unix ≤ U128_MAX ∧
        s.refQ32 + stepDelta RATE_BPS_PER_HOUR s slot unix ≤ U128_MAX ∧
        ¬ stepPanics RATE_BPS_PER_HOUR s p slot unix mode := by
  intro s
  have h : s.refQ32 ≤ P_MAX_Q32 :=
    stepChain_safe r (l.take k) hr (fun j hj => hp j (List.mem_of_mem_take hj))
  exact ⟨h, fun p slot unix mode =>
    ⟨(referenceStepAt_no_overflow _ s slot unix h).1,
      (referenceStepAt_no_overflow _ s slot unix h).2, stepPanics_never _ s p slot unix mode h⟩⟩


/-- A differential vector of the earlier repository (its file
    `diff/sample/math.secure_reference_step.jsonl`, not part of this repository) on which the Rust
    at commit 5a45cbd panics `min > max`: an `Open` step from a reference above `P_MAX_Q32` with a
    slot earlier than the stored one (zero allowed movement). -/
theorem stepPanics_vector : stepPanics 200 ⟨true, 945228797002606842953818353979, 8628474613279768,
    -268435457⟩ 17069736459245831626 8628474613279690 (-268429973) .open := by
  have hd : stepDelta 200 ⟨true, 945228797002606842953818353979, 8628474613279768, -268435457⟩
      8628474613279690 (-268429973) = 0 := by decide
  apply stepPanics_above
  · rw [hd]; decide
  · decide
  · rw [hd]; decide

end ColadaEngine.Secure
