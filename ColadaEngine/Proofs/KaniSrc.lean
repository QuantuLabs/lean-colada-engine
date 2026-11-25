/-
  Kani harnesses of `colada-engine/tests/` (commit 5a45cbd) settled for every value.

  `docs/KANI.md` maps each of the 133 harnesses to the theorem that implies it. This file holds
  the theorems no other module had: the two confidence/dispersion compositions of `math.rs`
  (specified here, since no other module specifies them) and the harness properties that
  needed one more step on top of the existing lemmas.
-/
import ColadaEngine.Spec.U256
import ColadaEngine.Proofs.U256
import ColadaEngine.Proofs.Rounding
import ColadaEngine.Spec.Secure

namespace ColadaEngine.KaniSrc

open ColadaEngine.Lemmas

/-! ## Specifications -/

/-- `math.rs:240` `compose_dispersion_bps`: the dispersion of two independent sources in basis
    points, `left + right + ⌈left·right / 10000⌉`, refused above 100 %.
    Inputs are `u16`; the `u64` arithmetic is checked in the Rust order (product, `+ 9999`,
    then the two sums), each failure reported as `U256Overflow`. -/
def composeDispersionBps (left right : Nat) : Except MathError Nat :=
  if U64_MAX < left * right then .error .u256Overflow
  else if U64_MAX < left * right + (BPS - 1) then .error .u256Overflow
  else
    let cross := (left * right + (BPS - 1)) / BPS
    if U64_MAX < left + right then .error .u256Overflow
    else if U64_MAX < left + right + cross then .error .u256Overflow
    else if BPS < left + right + cross then .error .outOfEnvelope
    else .ok (left + right + cross)

/-- `math.rs:221` `compose_confidence_bps`: the half-width of a `[lower, upper]` band around
    `point`, in basis points of `point`, rounded up (a wider band is never reported narrower).
    Inputs are `u128`. -/
def composeConfidenceBps (point lower upper : Nat) : Except MathError Nat :=
  if point = 0 ∨ lower = 0 ∨ point < lower ∨ upper < point then .error .invertedPriceBounds
  else if point < lower then .error .u256Underflow
  else if upper < point then .error .u256Underflow
  else do
    let deviation := max (point - lower) (upper - point)
    let wide ← Spec.checkedMulU64 (Spec.fromU128 deviation) BPS
    let c ← Spec.divCeilBounded wide (Spec.fromU128 point)
    let b ← Spec.tryU64 c
    if b ≤ 65535 then .ok b else .error .outOfEnvelope

/-! ## Dispersion -/

theorem bps_val : BPS = 10000 := rfl

/-- Closed form for every pair of `u16` inputs: the sum plus the rounded-up cross term, refused
    with `OutOfEnvelope` exactly when it exceeds 100 %. Precondition: both inputs are `u16`
    (the Rust parameter type). -/
theorem composeDispersionBps_eq (l r : Nat) (hl : l < 2 ^ 16) (hr : r < 2 ^ 16) :
    composeDispersionBps l r =
      if 10000 < l + r + ceilDiv (l * r) 10000 then .error .outOfEnvelope
      else .ok (l + r + ceilDiv (l * r) 10000) := by
  have hp : l * r ≤ (2 ^ 16) * (2 ^ 16) := Nat.mul_le_mul (Nat.le_of_lt hl) (Nat.le_of_lt hr)
  have h32 : (2 : Nat) ^ 16 * 2 ^ 16 = 4294967296 := by decide
  rw [h32] at hp
  have hu : U64_MAX = 18446744073709551615 := rfl
  unfold composeDispersionBps ceilDiv
  rw [hu, bps_val]
  generalize l * r = P at hp ⊢
  have hc : (P + 10000 - 1) / 10000 = (P + (10000 - 1)) / 10000 := rfl
  rw [hc]
  have hq : (P + (10000 - 1)) / 10000 ≤ 429497 := by omega
  simp only [show ¬ (18446744073709551615 < P) by omega,
    show ¬ (18446744073709551615 < P + (10000 - 1)) by omega,
    show ¬ (18446744073709551615 < l + r) by omega,
    show ¬ (18446744073709551615 < l + r + (P + (10000 - 1)) / 10000) by omega, ite_false]

/-- The composed dispersion is never below either source, never above 100 %, and never lower
    when either source widens: a riskier source can never make the market look safer.
    (`composed_dispersion_nondecreasing_*` for all `u16` values, not only the fixed 0, 1, 4000.) -/
theorem composeDispersionBps_ge_max (l r v : Nat) (hl : l < 2 ^ 16) (hr : r < 2 ^ 16)
    (h : composeDispersionBps l r = .ok v) : max l r ≤ v ∧ v ≤ 10000 := by
  rw [composeDispersionBps_eq l r hl hr] at h
  split at h
  · cases h
  · cases h; constructor <;> omega

/-- Monotone in both sources: if the wider pair is accepted, the narrower pair is accepted too
    and composes to no more. -/
theorem composeDispersionBps_mono (l r l' r' v' : Nat) (hl' : l' < 2 ^ 16) (hr' : r' < 2 ^ 16)
    (hll : l ≤ l') (hrr : r ≤ r') (h' : composeDispersionBps l' r' = .ok v') :
    ∃ v, composeDispersionBps l r = .ok v ∧ v ≤ v' := by
  have hl : l < 2 ^ 16 := Nat.lt_of_le_of_lt hll hl'
  have hr : r < 2 ^ 16 := Nat.lt_of_le_of_lt hrr hr'
  have hP : l * r ≤ l' * r' := Nat.mul_le_mul hll hrr
  have hC : ceilDiv (l * r) 10000 ≤ ceilDiv (l' * r') 10000 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hP _) _)
  rw [composeDispersionBps_eq l' r' hl' hr'] at h'
  rw [composeDispersionBps_eq l r hl hr]
  split at h'
  · cases h'
  · cases h'
    rw [ite_eq_right (by omega)]
    exact ⟨_, rfl, by omega⟩

/-- Two sources of at most 40 % each always compose (the harness domain `b ≤ 4000` never fails). -/
theorem composeDispersionBps_ok_le4000 (l r : Nat) (hl : l ≤ 4000) (hr : r ≤ 4000) :
    ∃ v, composeDispersionBps l r = .ok v := by
  have hP : l * r ≤ 4000 * 4000 := Nat.mul_le_mul hl hr
  rw [composeDispersionBps_eq l r (by omega) (by omega)]
  unfold ceilDiv
  generalize l * r = P at hP ⊢
  rw [ite_eq_right (by omega)]
  exact ⟨_, rfl⟩

/-- Everything `composed_dispersion_nondecreasing_{left,right}_fixed{0,1,4000}` asserts, for any
    fixed source `f ≤ 4000` and any `a ≤ b ≤ 4000`, on either side. -/
theorem composed_dispersion_nondecreasing (f a b : Nat) (hf : f ≤ 4000) (hab : a ≤ b)
    (hb : b ≤ 4000) (left : Bool) :
    let (l0, r0, l1, r1) := if left then (a, f, b, f) else (f, a, f, b)
    ∃ d0 d1, composeDispersionBps l0 r0 = .ok d0 ∧ composeDispersionBps l1 r1 = .ok d1 ∧
      d0 ≤ d1 ∧ max l0 r0 ≤ d0 ∧ max l1 r1 ≤ d1 ∧ d1 ≤ 10000 := by
  cases left <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · obtain ⟨d1, h1⟩ := composeDispersionBps_ok_le4000 f b hf hb
    obtain ⟨d0, h0, hle⟩ := composeDispersionBps_mono f a f b d1 (by omega) (by omega)
      (Nat.le_refl _) hab h1
    exact ⟨d0, d1, h0, h1, hle, (composeDispersionBps_ge_max _ _ _ (by omega) (by omega) h0).1,
      composeDispersionBps_ge_max _ _ _ (by omega) (by omega) h1⟩
  · obtain ⟨d1, h1⟩ := composeDispersionBps_ok_le4000 b f hb hf
    obtain ⟨d0, h0, hle⟩ := composeDispersionBps_mono a f b f d1 (by omega) (by omega)
      hab (Nat.le_refl _) h1
    exact ⟨d0, d1, h0, h1, hle, (composeDispersionBps_ge_max _ _ _ (by omega) (by omega) h0).1,
      composeDispersionBps_ge_max _ _ _ (by omega) (by omega) h1⟩

/-! ## Confidence -/

/-- Closed form for every valid band of `u128` prices: the deviation in basis points rounded
    up; a result of `2^64` or more is refused with `InvalidNarrowing` and one between 65536 and
    `2^64` with `OutOfEnvelope`. Precondition: all three are `u128` (the Rust types) and
    `0 < lower ≤ point ≤ upper` (otherwise `InvertedPriceBounds`, see the definition). -/
theorem composeConfidenceBps_eq (point lower upper : Nat) (hlo : 0 < lower) (hlp : lower ≤ point)
    (hpu : point ≤ upper) (hu : upper ≤ U128_MAX) :
    composeConfidenceBps point lower upper =
      let c := ceilDiv (max (point - lower) (upper - point) * 10000) point
      if c < 2 ^ 64 then (if c ≤ 65535 then .ok c else .error .outOfEnvelope)
      else .error .invalidNarrowing := by
  have hp : 0 < point := Nat.lt_of_lt_of_le hlo hlp
  have hdev : max (point - lower) (upper - point) ≤ U128_MAX := by
    have := Nat.max_le.2 ⟨Nat.le_trans (Nat.sub_le point lower) (Nat.le_trans hpu hu),
      Nat.le_trans (Nat.sub_le upper point) hu⟩
    exact this
  have hw : max (point - lower) (upper - point) * 10000 < 2 ^ 256 := by
    have hm : U128_MAX * 10000 < 2 ^ 256 := by unfold U128_MAX; decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hdev) hm
  unfold composeConfidenceBps
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Spec.checkedMulU64, Spec.fromU128, bps_val, hw, ite_true, bind, Except.bind,
    Proofs.divCeilBounded_eq _ _ hw, Nat.pos_iff_ne_zero.1 hp, ite_false, Spec.tryU64]
  generalize ceilDiv (max (point - lower) (upper - point) * 10000) point = c
  by_cases h1 : c < 2 ^ 64 <;> simp only [h1, ite_true, ite_false]

/-- The confidence never understates the band: `c` is the least number of basis points whose
    width covers the farther edge. -/
theorem composeConfidenceBps_rounds_up (point lower upper c : Nat) (hlo : 0 < lower)
    (hlp : lower ≤ point) (hpu : point ≤ upper) (hu : upper ≤ U128_MAX)
    (h : composeConfidenceBps point lower upper = .ok c) :
    max (point - lower) (upper - point) * 10000 ≤ c * point ∧
      ∀ a, max (point - lower) (upper - point) * 10000 ≤ a * point → c ≤ a := by
  have hp : 0 < point := Nat.lt_of_lt_of_le hlo hlp
  rw [composeConfidenceBps_eq point lower upper hlo hlp hpu hu] at h
  simp only at h
  split at h
  · split at h
    · cases h
      exact ⟨(ceil_bounds _ _ hp).1, fun a ha => (ceil_le_iff _ _ _ hp).2 ha⟩
    · cases h
  · cases h

/-- A band no wider on the upper side than the price itself has confidence at most 100 %. -/
theorem composeConfidenceBps_le_bps (point lower upper c : Nat) (hlo : 0 < lower)
    (hlp : lower ≤ point) (hpu : point ≤ upper) (hu : upper ≤ U128_MAX)
    (hup : upper - point ≤ point) (h : composeConfidenceBps point lower upper = .ok c) :
    c ≤ 10000 := by
  have hp : 0 < point := Nat.lt_of_lt_of_le hlo hlp
  have := (composeConfidenceBps_rounds_up point lower upper c hlo hlp hpu hu h).2 10000
  apply this
  rw [Nat.mul_comm 10000 point]
  exact Nat.mul_le_mul_right _ (Nat.max_le.2 ⟨Nat.sub_le _ _, hup⟩)

/-- The confidence is refused with `OutOfEnvelope` for a band whose upper edge is eight times
    the price (case 3 of `confidence_rounding_matches_symmetric_breaker_band`), for every price. -/
theorem composeConfidenceBps_wide_band (point : Nat) (hp : 0 < point) (hu : 8 * point ≤ U128_MAX) :
    composeConfidenceBps point point (8 * point) = .error .outOfEnvelope := by
  rw [composeConfidenceBps_eq point point (8 * point) hp (Nat.le_refl _) (by omega) hu]
  have hm : max (point - point) (8 * point - point) * 10000 = 70000 * point := by
    rw [Nat.sub_self, Nat.zero_max]; omega
  have hc : ceilDiv (70000 * point) point = 70000 := ceilDiv_mul_self 70000 point hp
  simp only [hm, hc]
  rfl

/-- Bands that are not ordered are refused with `InvertedPriceBounds` (cases 1 and 2). -/
theorem composeConfidenceBps_inverted (point lower upper : Nat)
    (h : point = 0 ∨ lower = 0 ∨ point < lower ∨ upper < point) :
    composeConfidenceBps point lower upper = .error .invertedPriceBounds := by
  unfold composeConfidenceBps; rw [ite_eq_left h]

/-- In a symmetric band of half-width `dev` around an integer price `base` (prices as Q64.64),
    the confidence is exactly `⌈10000·dev / base⌉`. -/
theorem composeConfidenceBps_symmetric (base dev : Nat) (hd : dev < base)
    (hb : base + dev ≤ U64_MAX) :
    composeConfidenceBps (base * 2 ^ 64) ((base - dev) * 2 ^ 64) ((base + dev) * 2 ^ 64) =
      .ok (ceilDiv (10000 * dev) base) := by
  have hQ : 0 < (2 : Nat) ^ 64 := by decide
  have hbp : 0 < base := by omega
  have hupper : (base + dev) * 2 ^ 64 ≤ U128_MAX := by
    have : (base + dev) * 2 ^ 64 ≤ U64_MAX * 2 ^ 64 := Nat.mul_le_mul_right _ hb
    exact Nat.le_trans this (by unfold U64_MAX U128_MAX; decide)
  have hdev : max (base * 2 ^ 64 - (base - dev) * 2 ^ 64) ((base + dev) * 2 ^ 64 - base * 2 ^ 64)
      = dev * 2 ^ 64 := by
    rw [← Nat.sub_mul, ← Nat.sub_mul]
    have e1 : base - (base - dev) = dev := by omega
    have e2 : base + dev - base = dev := by omega
    rw [e1, e2, Nat.max_self]
  have hpos : 0 < base * 2 ^ 64 := Nat.mul_pos hbp hQ
  have key : ceilDiv (dev * 2 ^ 64 * 10000) (base * 2 ^ 64) = ceilDiv (10000 * dev) base := by
    generalize (2 : Nat) ^ 64 = Q at hQ hpos ⊢
    have e1 : dev * Q * 10000 = 10000 * dev * Q := by ac_rfl
    rw [e1]
    apply Nat.le_antisymm
    · rw [ceil_le_iff _ _ _ hpos]
      have := Nat.mul_le_mul_right Q (ceil_bounds (10000 * dev) base hbp).1
      rwa [Nat.mul_assoc (ceilDiv _ _)] at this
    · rw [ceil_le_iff _ _ _ hbp]
      have := (ceil_bounds (10000 * dev * Q) (base * Q) hpos).1
      rw [← Nat.mul_assoc] at this
      exact Nat.le_of_mul_le_mul_right this hQ
  rw [composeConfidenceBps_eq _ _ _ (Nat.mul_pos (by omega) hQ)
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ (by omega)) hupper]
  simp only [hdev, key]
  have hc : ceilDiv (10000 * dev) base ≤ 10000 := by
    rw [ceil_le_iff _ _ _ hbp]; exact Nat.mul_le_mul_left 10000 (Nat.le_of_lt hd)
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- The 5 % breaker on a symmetric oracle move: an open at `base ± dev` against a reference at
    `base` is allowed exactly when `10000·dev ≤ 500·base`, on either side and for buys and sells. -/
theorem breaker_symmetric (base dev : Nat) (lowerSide buy : Bool) (hd : dev ≤ base) :
    Secure.breakerAllowsOpen (if lowerSide then base - dev else base + dev) (base * 2 ^ 32) buy =
      decide (10000 * dev ≤ 500 * base) := by
  have hQ : 0 < (2 : Nat) ^ 32 := by decide
  have hdiff : (if (if lowerSide then base - dev else base + dev) * 2 ^ 32 ≤ base * 2 ^ 32 then
      base * 2 ^ 32 - (if lowerSide then base - dev else base + dev) * 2 ^ 32
      else (if lowerSide then base - dev else base + dev) * 2 ^ 32 - base * 2 ^ 32) =
      dev * 2 ^ 32 := by
    cases lowerSide
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h0 : dev = 0
      · subst h0; simp
      · rw [ite_eq_right (fun h => by
            have := Nat.le_of_mul_le_mul_right h hQ; omega), ← Nat.sub_mul]
        congr 1; omega
    · simp only [ite_true]
      rw [ite_eq_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)), ← Nat.sub_mul]
      congr 1; omega
  unfold Secure.breakerAllowsOpen Secure.breakerAllowsOpenSides
  simp only [Secure.BREAKER_BOTH_SIDES, Bool.not_true, Bool.false_and, Bool.or_false]
  rw [hdiff]
  unfold Secure.BREAKER_BPS
  generalize (2 : Nat) ^ 32 = Q at hQ ⊢
  have e1 : dev * Q * 10000 = 10000 * dev * Q := by ac_rfl
  have e2 : 500 * (base * Q) = 500 * base * Q := by ac_rfl
  rw [e1, e2]
  exact decide_eq_decide.2
    ⟨fun h => Nat.le_of_mul_le_mul_right h hQ, fun h => Nat.mul_le_mul_right Q h⟩

end ColadaEngine.KaniSrc
