/-
  Kani harnesses of `colada-engine/tests/` (commit 5a45cbd) settled for every value.

  `docs/KANI.md` maps each of the 133 harnesses to the theorem that implies it. This file holds
  the theorems no other module had: the two confidence/dispersion compositions of `math.rs`
  (specified in `Spec/Compose.lean`) and the harness properties that needed one more step on
  top of the existing lemmas.
-/
import ColadaEngine.Spec.U256
import ColadaEngine.Spec.Compose
import ColadaEngine.Proofs.U256
import ColadaEngine.Proofs.Rounding
import ColadaEngine.Proofs.Secure
import ColadaEngine.Proofs.Funding

namespace ColadaEngine.KaniSrc

open ColadaEngine.Lemmas

/-! ## The specifications `Compose.composeDispersionBps` and `Compose.composeConfidenceBps`
    (`Spec/Compose.lean`) as plain conditionals -/

/-- `Compose.composeDispersionBps` (`math.rs:240`) as one conditional: the four `u64` checks in
    the Rust order (product, `+ 9999`, the two sums), then the 100 % envelope. Holds for every
    input; the closed form below then shows the four overflow exits are never taken. -/
theorem composeDispersionBps_checks (l r : Nat) :
    Compose.composeDispersionBps l r =
      if U64_MAX < l * r then .error .u256Overflow
      else if U64_MAX < l * r + (BPS - 1) then .error .u256Overflow
      else
        let cross := (l * r + (BPS - 1)) / BPS
        if U64_MAX < l + r then .error .u256Overflow
        else if U64_MAX < l + r + cross then .error .u256Overflow
        else if BPS < l + r + cross then .error .outOfEnvelope
        else .ok (l + r + cross) := by
  unfold Compose.composeDispersionBps Compose.checkedU64
  have e1 : BPS - 1 = 9999 := rfl
  have e2 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have e3 : U64_MAX = 18446744073709551615 := rfl
  have e4 : BPS = 10000 := rfl
  rw [e1, e2, e3, e4]
  generalize l * r = P
  generalize hq : (P + 9999) / 10000 = q
  by_cases h1 : P < 18446744073709551616 <;>
  by_cases h2 : P + 9999 < 18446744073709551616 <;>
  by_cases h3 : l + r < 18446744073709551616 <;>
  by_cases h4 : l + r + q < 18446744073709551616 <;>
  by_cases h5 : 10000 < l + r + q <;>
  simp only [hq, h1, h2, h3, h4, h5, ite_true, ite_false, bind, Except.bind, pure, Except.pure, throw,
    throwThe, MonadExceptOf.throw, show (18446744073709551615 < P) ↔ ¬ P < 18446744073709551616 by omega,
    show (18446744073709551615 < P + 9999) ↔ ¬ P + 9999 < 18446744073709551616 by omega,
    show (18446744073709551615 < l + r) ↔ ¬ l + r < 18446744073709551616 by omega,
    show (18446744073709551615 < l + r + q) ↔ ¬ l + r + q < 18446744073709551616 by omega,
    not_true, not_false_eq_true]

/-- `Compose.composeConfidenceBps` (`math.rs:221`) with the two `checked_sub` exits written out:
    the `InvertedPriceBounds` check comes first, so both `U256Underflow` exits are dead; then
    the `U256` multiply, the rounded-up division, `try_u64` and the `u16` envelope. Holds for
    every input. -/
theorem composeConfidenceBps_checks (point lower upper : Nat) :
    Compose.composeConfidenceBps point lower upper =
      if point = 0 ∨ lower = 0 ∨ point < lower ∨ upper < point then .error .invertedPriceBounds
      else if point < lower then .error .u256Underflow
      else if upper < point then .error .u256Underflow
      else (do
        let deviation := max (point - lower) (upper - point)
        let wide ← Spec.checkedMulU64 (Spec.fromU128 deviation) BPS
        let c ← Spec.divCeilBounded wide (Spec.fromU128 point)
        let b ← Spec.tryU64 c
        if b ≤ 65535 then .ok b else .error .outOfEnvelope : Except MathError Nat) := by
  unfold Compose.composeConfidenceBps Compose.subU128 Compose.toU16
  by_cases h : point = 0 ∨ lower = 0 ∨ lower > point ∨ point > upper
  · have h' : point = 0 ∨ lower = 0 ∨ point < lower ∨ upper < point := h
    simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · have a : ¬ point < lower := by omega
    have b : ¬ upper < point := by omega
    have c : lower ≤ point := by omega
    have d : point ≤ upper := by omega
    have p0 : ¬ point = 0 := by omega
    have l0 : ¬ lower = 0 := by omega
    simp only [p0, l0, a, b, c, d, or_self, ite_false, ite_true, bind, Except.bind]
    have e : ∀ v : Nat, (v < 2 ^ 16) = (v ≤ 65535) := fun v => propext (by omega)
    simp only [e]

/-! ## Dispersion -/

theorem bps_val : BPS = 10000 := rfl

/-- Closed form for every pair of `u16` inputs: the sum plus the rounded-up cross term, refused
    with `OutOfEnvelope` exactly when it exceeds 100 %. Precondition: both inputs are `u16`
    (the Rust parameter type). -/
theorem composeDispersionBps_eq (l r : Nat) (hl : l < 2 ^ 16) (hr : r < 2 ^ 16) :
    Compose.composeDispersionBps l r =
      if 10000 < l + r + ceilDiv (l * r) 10000 then .error .outOfEnvelope
      else .ok (l + r + ceilDiv (l * r) 10000) := by
  have hp : l * r ≤ (2 ^ 16) * (2 ^ 16) := Nat.mul_le_mul (Nat.le_of_lt hl) (Nat.le_of_lt hr)
  have h32 : (2 : Nat) ^ 16 * 2 ^ 16 = 4294967296 := by decide
  rw [h32] at hp
  have hu : U64_MAX = 18446744073709551615 := rfl
  rw [composeDispersionBps_checks]
  unfold ceilDiv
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
    (h : Compose.composeDispersionBps l r = .ok v) : max l r ≤ v ∧ v ≤ 10000 := by
  rw [composeDispersionBps_eq l r hl hr] at h
  split at h
  · cases h
  · cases h; constructor <;> omega

/-- Monotone in both sources: if the wider pair is accepted, the narrower pair is accepted too
    and composes to no more. -/
theorem composeDispersionBps_mono (l r l' r' v' : Nat) (hl' : l' < 2 ^ 16) (hr' : r' < 2 ^ 16)
    (hll : l ≤ l') (hrr : r ≤ r') (h' : Compose.composeDispersionBps l' r' = .ok v') :
    ∃ v, Compose.composeDispersionBps l r = .ok v ∧ v ≤ v' := by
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
    ∃ v, Compose.composeDispersionBps l r = .ok v := by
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
    ∃ d0 d1, Compose.composeDispersionBps l0 r0 = .ok d0 ∧ Compose.composeDispersionBps l1 r1 = .ok d1 ∧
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
    Compose.composeConfidenceBps point lower upper =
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
  rw [composeConfidenceBps_checks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Spec.checkedMulU64, Spec.fromU128, bps_val, hw, ite_true, bind, Except.bind,
    Proofs.divCeilBounded_eq _ _ hw, Nat.pos_iff_ne_zero.1 hp, ite_false, Spec.tryU64]
  generalize ceilDiv (max (point - lower) (upper - point) * 10000) point = c
  by_cases h1 : c < 2 ^ 64 <;> simp only [h1, ite_true, ite_false]

/-- The confidence never understates the band: `c` is the least number of basis points whose
    width covers the farther edge. -/
theorem composeConfidenceBps_rounds_up (point lower upper c : Nat) (hlo : 0 < lower)
    (hlp : lower ≤ point) (hpu : point ≤ upper) (hu : upper ≤ U128_MAX)
    (h : Compose.composeConfidenceBps point lower upper = .ok c) :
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
    (hup : upper - point ≤ point) (h : Compose.composeConfidenceBps point lower upper = .ok c) :
    c ≤ 10000 := by
  have hp : 0 < point := Nat.lt_of_lt_of_le hlo hlp
  have := (composeConfidenceBps_rounds_up point lower upper c hlo hlp hpu hu h).2 10000
  apply this
  rw [Nat.mul_comm 10000 point]
  exact Nat.mul_le_mul_right _ (Nat.max_le.2 ⟨Nat.sub_le _ _, hup⟩)

/-- The confidence is refused with `OutOfEnvelope` for a band whose upper edge is eight times
    the price (case 3 of `confidence_rounding_matches_symmetric_breaker_band`), for every price. -/
theorem composeConfidenceBps_wide_band (point : Nat) (hp : 0 < point) (hu : 8 * point ≤ U128_MAX) :
    Compose.composeConfidenceBps point point (8 * point) = .error .outOfEnvelope := by
  rw [composeConfidenceBps_eq point point (8 * point) hp (Nat.le_refl _) (by omega) hu]
  have hm : max (point - point) (8 * point - point) * 10000 = 70000 * point := by
    rw [Nat.sub_self, Nat.zero_max]; omega
  have hc : ceilDiv (70000 * point) point = 70000 := ceilDiv_mul_self 70000 point hp
  simp only [hm, hc]
  rfl

/-- Bands that are not ordered are refused with `InvertedPriceBounds` (cases 1 and 2). -/
theorem composeConfidenceBps_inverted (point lower upper : Nat)
    (h : point = 0 ∨ lower = 0 ∨ point < lower ∨ upper < point) :
    Compose.composeConfidenceBps point lower upper = .error .invertedPriceBounds := by
  rw [composeConfidenceBps_checks, ite_eq_left h]

/-- In a symmetric band of half-width `dev` around an integer price `base` (prices as Q64.64),
    the confidence is exactly `⌈10000·dev / base⌉`. -/
theorem composeConfidenceBps_symmetric (base dev : Nat) (hd : dev < base)
    (hb : base + dev ≤ U64_MAX) :
    Compose.composeConfidenceBps (base * 2 ^ 64) ((base - dev) * 2 ^ 64) ((base + dev) * 2 ^ 64) =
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

/-! ## Secure fill -/

/-- Closed form of a buy fill (`math.rs:612`): with `s` the worse of oracle and reference
    (`max`), the fill is `⌈max(⌈s·x / p⌉, s) / 2^32⌉`, refused only when `s·x` overflows 256 bits
    or the fill does not fit `u64`. Precondition: `0 < p` (the oracle price; the Rust replaces 0
    by 1, the harnesses assume `p ≥ 1`). -/
theorem checkedFill_buy_eq (x p ref : Nat) (hp : 0 < p) :
    Secure.checkedFill x p ref true =
      if U256_MAX < max (p * 2 ^ 32) ref * x then .error .u256Overflow
      else if U64_MAX < ceilDiv (if max (p * 2 ^ 32) ref < ceilDiv (max (p * 2 ^ 32) ref * x) p
          then ceilDiv (max (p * 2 ^ 32) ref * x) p else max (p * 2 ^ 32) ref) (2 ^ 32) then
        .error .invalidNarrowing
      else .ok (ceilDiv (if max (p * 2 ^ 32) ref < ceilDiv (max (p * 2 ^ 32) ref * x) p
          then ceilDiv (max (p * 2 ^ 32) ref * x) p else max (p * 2 ^ 32) ref) (2 ^ 32)) := by
  have hm : max p 1 = p := Nat.max_eq_left hp
  unfold Secure.checkedFill
  simp only [ite_true, hm]

/-- Closed form of a sell fill: with `s` the worse of oracle and reference (`min`), the fill is
    `max(⌊min(⌊s·x / p⌋, s) / 2^32⌋, 1)`. Precondition: `0 < p`. -/
theorem checkedFill_sell_eq (x p ref : Nat) (hp : 0 < p) :
    Secure.checkedFill x p ref false =
      if U256_MAX < min (p * 2 ^ 32) ref * x then .error .u256Overflow
      else if U64_MAX < (if min (p * 2 ^ 32) ref * x / p < min (p * 2 ^ 32) ref
          then min (p * 2 ^ 32) ref * x / p else min (p * 2 ^ 32) ref) / 2 ^ 32 then
        .error .invalidNarrowing
      else .ok (max ((if min (p * 2 ^ 32) ref * x / p < min (p * 2 ^ 32) ref
          then min (p * 2 ^ 32) ref * x / p else min (p * 2 ^ 32) ref) / 2 ^ 32) 1) := by
  have hm : max p 1 = p := Nat.max_eq_left hp
  unfold Secure.checkedFill
  simp only [Bool.false_eq_true, ite_false, hm]

theorem ok_of_ite2 {ε α : Type} {a b : Prop} [Decidable a] [Decidable b] {e1 e2 : ε} {V v : α}
    (h : (if a then Except.error e1 else if b then Except.error e2 else Except.ok V) =
      Except.ok v) : V = v := by
  by_cases ha : a
  · rw [ite_eq_left ha] at h; cases h
  · rw [ite_eq_right ha] at h
    by_cases hb : b
    · rw [ite_eq_left hb] at h; cases h
    · rw [ite_eq_right hb] at h; cases h; rfl

theorem ite_max_le (s q a : Nat) : (if s < q then q else s) ≤ a ↔ q ≤ a ∧ s ≤ a := by
  split <;> omega

theorem le_ite_min (s q a : Nat) : a ≤ (if q < s then q else s) ↔ a ≤ q ∧ a ≤ s := by
  split <;> omega

/-- A buy fill is the cheapest price that is no better than the worse of oracle and reference
    (`s ≤ a·2^32`) and no better than the matcher's quote rescaled to that price
    (`s·x ≤ a·p·2^32`): the trader can never buy below either bound, and is never charged more
    than the rounding needs. -/
theorem checkedFill_buy_least (x p ref v : Nat) (hp : 0 < p)
    (h : Secure.checkedFill x p ref true = .ok v) (a : Nat) :
    v ≤ a ↔ max (p * 2 ^ 32) ref ≤ a * 2 ^ 32 ∧
      max (p * 2 ^ 32) ref * x ≤ a * (p * 2 ^ 32) := by
  rw [checkedFill_buy_eq x p ref hp] at h
  have hv := ok_of_ite2 h
  subst hv
  have hQ : 0 < (2 : Nat) ^ 32 := by decide
  rw [ceil_le_iff _ _ _ hQ, ite_max_le, ceil_le_iff _ _ _ hp]
  have e : a * 2 ^ 32 * p = a * (p * 2 ^ 32) := by ac_rfl
  rw [e]; exact And.comm

/-- A sell fill (when above the floor of 1) is the highest price that is no better than the
    worse of oracle and reference and no better than the rescaled quote. -/
theorem checkedFill_sell_greatest (x p ref v : Nat) (hp : 0 < p)
    (h : Secure.checkedFill x p ref false = .ok v) :
    ∃ w, v = max w 1 ∧ ∀ a, a ≤ w ↔ a * 2 ^ 32 ≤ min (p * 2 ^ 32) ref ∧
      a * (p * 2 ^ 32) ≤ min (p * 2 ^ 32) ref * x := by
  rw [checkedFill_sell_eq x p ref hp] at h
  have hv := ok_of_ite2 h
  subst hv
  refine ⟨_, rfl, fun a => ?_⟩
  have hQ : 0 < (2 : Nat) ^ 32 := by decide
  rw [le_floor_iff _ _ _ hQ, le_ite_min, le_floor_iff _ _ _ hp]
  have e : a * 2 ^ 32 * p = a * (p * 2 ^ 32) := by ac_rfl
  rw [e]; exact And.comm

/-- A sell always succeeds for `u64` quote and oracle price: no input reaches either error. -/
theorem checkedFill_sell_ok (x p ref : Nat) (hp : 0 < p) (hx : x ≤ U64_MAX) (hpm : p ≤ U64_MAX) :
    ∃ v, Secure.checkedFill x p ref false = .ok v := by
  rw [checkedFill_sell_eq x p ref hp]
  have hQ : 0 < (2 : Nat) ^ 32 := by decide
  have hs : min (p * 2 ^ 32) ref ≤ p * 2 ^ 32 := Nat.min_le_left _ _
  have hsx : min (p * 2 ^ 32) ref * x ≤ U64_MAX * 2 ^ 32 * U64_MAX :=
    Nat.mul_le_mul (Nat.le_trans hs (Nat.mul_le_mul_right _ hpm)) hx
  have hb : U64_MAX * 2 ^ 32 * U64_MAX ≤ U256_MAX := by unfold U64_MAX U256_MAX; decide
  have hw : (if min (p * 2 ^ 32) ref * x / p < min (p * 2 ^ 32) ref
      then min (p * 2 ^ 32) ref * x / p else min (p * 2 ^ 32) ref) / 2 ^ 32 ≤ U64_MAX := by
    have : (if min (p * 2 ^ 32) ref * x / p < min (p * 2 ^ 32) ref
        then min (p * 2 ^ 32) ref * x / p else min (p * 2 ^ 32) ref) ≤ p * 2 ^ 32 := by
      split <;> omega
    exact Nat.le_trans (Nat.div_le_div_right this) (by rw [Nat.mul_div_cancel _ hQ]; exact hpm)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨_, rfl⟩

/-- A buy succeeds whenever the reference-scaled quote `s·x` fits `u64` (every harness fixture:
    `x, p ≤ 255`, reference below `2^41`). -/
theorem checkedFill_buy_ok (x p ref : Nat) (hp : 0 < p) (hx : 0 < x)
    (hsx : max (p * 2 ^ 32) ref * x ≤ U64_MAX) :
    ∃ v, Secure.checkedFill x p ref true = .ok v := by
  rw [checkedFill_buy_eq x p ref hp]
  have hQ : 0 < (2 : Nat) ^ 32 := by decide
  generalize max (p * 2 ^ 32) ref = s at hsx ⊢
  have h1 : ceilDiv (s * x) p ≤ s * x := by
    rw [ceil_le_iff _ _ _ hp]; exact Nat.le_mul_of_pos_right _ hp
  have h2 : s ≤ s * x := Nat.le_mul_of_pos_right _ hx
  have h3 : (if s < ceilDiv (s * x) p then ceilDiv (s * x) p else s) ≤ s * x := by
    rw [ite_max_le]; exact ⟨h1, h2⟩
  have h4 : ceilDiv (if s < ceilDiv (s * x) p then ceilDiv (s * x) p else s) (2 ^ 32) ≤ s * x := by
    rw [ceil_le_iff _ _ _ hQ]; exact Nat.le_trans h3 (Nat.le_mul_of_pos_right _ hQ)
  have hb : U64_MAX ≤ U256_MAX := by unfold U64_MAX U256_MAX; decide
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨_, rfl⟩

/-- Everything `secure_fill_checked_directional_rounding_bounds_*_buy` asserts, for every
    `p ≥ 1`, every `x` and every reference: the buy fill is at least the quote and the oracle price, covers
    both bounds, and one unit less would not. -/
theorem secure_fill_buy_bounds (x p ref v : Nat) (hp : 0 < p)
    (h : Secure.checkedFill x p ref true = .ok v) :
    x ≤ v ∧ p ≤ v ∧ max (p * 2 ^ 32) ref ≤ v * 2 ^ 32 ∧
      max (p * 2 ^ 32) ref * x ≤ v * (p * 2 ^ 32) ∧
      ((v - 1) * 2 ^ 32 < max (p * 2 ^ 32) ref ∨
        (v - 1) * (p * 2 ^ 32) < max (p * 2 ^ 32) ref * x) := by
  have hQ : 0 < (2 : Nat) ^ 32 := by decide
  have hself := (checkedFill_buy_least x p ref v hp h v).1 (Nat.le_refl _)
  have hpQ : 0 < p * 2 ^ 32 := Nat.mul_pos hp hQ
  have hvp : p ≤ v := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.le_max_left _ _) hself.1) hQ
  have hvx : x ≤ v := by
    have : p * 2 ^ 32 * x ≤ max (p * 2 ^ 32) ref * x := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    have := Nat.le_trans this hself.2
    rw [Nat.mul_comm (p * 2 ^ 32) x] at this
    exact Nat.le_of_mul_le_mul_right this hpQ
  refine ⟨hvx, hvp, hself.1, hself.2, ?_⟩
  have hmin := checkedFill_buy_least x p ref v hp h (v - 1)
  have : ¬ (v ≤ v - 1) := by omega
  rw [hmin] at this
  by_cases h1 : max (p * 2 ^ 32) ref ≤ (v - 1) * 2 ^ 32
  · exact Or.inr (Nat.lt_of_not_le (fun h2 => this ⟨h1, h2⟩))
  · exact Or.inl (Nat.lt_of_not_le h1)

/-- Everything `secure_fill_checked_directional_rounding_bounds_*_sell` asserts, for every
    `x, p ≥ 1` and every reference: the sell fill lies in `[1, min(x, p)]`, a fill above the floor
    of 1 is covered by both bounds, and one unit more would not be. -/
theorem secure_fill_sell_bounds (x p ref v : Nat) (hp : 0 < p) (hx : 0 < x)
    (h : Secure.checkedFill x p ref false = .ok v) :
    1 ≤ v ∧ v ≤ x ∧ v ≤ p ∧
      (1 < v → v * 2 ^ 32 ≤ min (p * 2 ^ 32) ref ∧ v * (p * 2 ^ 32) ≤ min (p * 2 ^ 32) ref * x) ∧
      (min (p * 2 ^ 32) ref < (v + 1) * 2 ^ 32 ∨
        min (p * 2 ^ 32) ref * x < (v + 1) * (p * 2 ^ 32)) := by
  have hQ : 0 < (2 : Nat) ^ 32 := by decide
  have hpQ : 0 < p * 2 ^ 32 := Nat.mul_pos hp hQ
  obtain ⟨w, rfl, hw⟩ := checkedFill_sell_greatest x p ref v hp h
  have hself := (hw w).1 (Nat.le_refl _)
  have hwp : w ≤ p := Nat.le_of_mul_le_mul_right
    (Nat.le_trans hself.1 (Nat.min_le_left _ _)) hQ
  have hwx : w ≤ x := by
    have : min (p * 2 ^ 32) ref * x ≤ p * 2 ^ 32 * x := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    have := Nat.le_trans hself.2 this
    rw [Nat.mul_comm (p * 2 ^ 32) x] at this
    exact Nat.le_of_mul_le_mul_right this hpQ
  refine ⟨Nat.le_max_right _ _, Nat.max_le.2 ⟨hwx, hx⟩, Nat.max_le.2 ⟨hwp, hp⟩, ?_, ?_⟩
  · intro h1
    have : max w 1 = w := by omega
    rw [this]; exact hself
  · have : ¬ (max w 1 + 1 ≤ w) := by omega
    rw [hw] at this
    by_cases h1 : (max w 1 + 1) * 2 ^ 32 ≤ min (p * 2 ^ 32) ref
    · exact Or.inr (Nat.lt_of_not_le (fun h2 => this ⟨h1, h2⟩))
    · exact Or.inl (Nat.lt_of_not_le h1)

/-! ## Error precedence -/

/-- `checked_price_bounds` (math.rs:297) reports a zero bound before an inverted band, for every
    pair of prices (`conversion_validation_precedence`). -/
theorem checkedPriceBounds_errors (lo hi : Nat) :
    ((lo = 0 ∨ hi = 0) → checkedPriceBounds lo hi = .error .zeroPrice) ∧
    (0 < lo → 0 < hi → hi < lo → checkedPriceBounds lo hi = .error .invertedPriceBounds) := by
  unfold checkedPriceBounds
  constructor
  · intro h; rw [ite_eq_left h]
  · intro h1 h2 h3
    rw [ite_eq_right (by omega), ite_eq_left (show lo > hi from h3)]

/-- An open requirement with unsupported decimals is refused with `InvalidDecimals` before any
    other check, whatever the margin, prices and free atoms. -/
theorem openPreHaircutRequirement_invalid_decimals (im free d : Nat) (pr : PriceBoundsQ64)
    (hd : ¬ (6 ≤ d ∧ d ≤ 9)) :
    openPreHaircutRequirement im pr d free = .error .invalidDecimals := by
  have hs : collateralScale d = .error .invalidDecimals := by
    unfold collateralScale; split <;> first | rfl | omega
  unfold openPreHaircutRequirement
  rw [hs]; rfl

/-- `funded_net_and_capped` (math.rs:490) refuses with `OutOfEnvelope` a zero size, a size above
    `2^44`, a zero entry or a zero exit price, whatever the indexes and allocation. -/
theorem fundedNet_outOfEnvelope (size : Int) (entry exit : Nat) (cp cur : Int) (alloc : Nat)
    (credit : Bool)
    (h : size.natAbs = 0 ∨ 2 ^ 44 < size.natAbs ∨ entry = 0 ∨ exit = 0) :
    Funding.fundedNet size entry exit cp cur alloc credit = .error .outOfEnvelope := by
  unfold Funding.fundedNet
  dsimp only
  rw [ite_eq_left (by unfold Funding.FUNDED_MAX_ENTRY; exact h)]

/-! ## Secure reference step -/

/-- The allowed movement of one non-frozen step, as `referenceStepAt` (math.rs:554) computes it. -/
def stepDelta (rate : Nat) (r : Secure.Reference) (slot : Nat) (unix : Int) : Nat :=
  r.refQ32 * min (rate * min ((max (max Secure.I64_MIN (min Secure.I64_MAX (unix - r.unix))) 0).toNat
    * 1000) ((slot - r.slot) * Secure.SLOT_MS)) (Secure.STEP_CAP_BPS * Secure.HOUR_MS) /
    (10000 * Secure.HOUR_MS)

theorem referenceStepAt_unfold (rate : Nat) (r : Secure.Reference) (p slot : Nat) (unix : Int)
    (mode : Secure.StepMode) (hf : mode ≠ .frozen) :
    Secure.referenceStepAt rate r p slot unix mode =
      if r.refQ32 - stepDelta rate r slot unix ≤ p * 2 ^ 32 ∧
          p * 2 ^ 32 ≤ min (r.refQ32 + stepDelta rate r slot unix) Secure.P_MAX_Q32 then
        ⟨r.lifted, p * 2 ^ 32, max r.slot slot, max r.unix unix⟩
      else if stepDelta rate r slot unix = 0 ∧ mode = .fresh then r
      else ⟨r.lifted, Secure.clampNat (p * 2 ^ 32) (r.refQ32 - stepDelta rate r slot unix)
        (min (r.refQ32 + stepDelta rate r slot unix) Secure.P_MAX_Q32), max r.slot slot,
        max r.unix unix⟩ := by
  unfold Secure.referenceStepAt
  rw [ite_eq_right hf]
  rfl

/-- With no elapsed time on either clock the allowed movement is zero. -/
theorem stepDelta_zero (rate : Nat) (r : Secure.Reference) (slot : Nat) (unix : Int)
    (hz : slot ≤ r.slot ∨ unix ≤ r.unix) : stepDelta rate r slot unix = 0 := by
  unfold stepDelta
  have h : min ((max (max Secure.I64_MIN (min Secure.I64_MAX (unix - r.unix))) 0).toNat * 1000)
      ((slot - r.slot) * Secure.SLOT_MS) = 0 := by
    rcases hz with h | h
    · have : slot - r.slot = 0 := by omega
      rw [this, Nat.zero_mul, Nat.min_zero]
    · have : (max (max Secure.I64_MIN (min Secure.I64_MAX (unix - r.unix))) 0).toNat = 0 := by
        unfold Secure.I64_MIN Secure.I64_MAX; omega
      rw [this, Nat.zero_mul, Nat.zero_min]
  rw [h, Nat.mul_zero, Nat.zero_min, Nat.mul_zero, Nat.zero_div]

/-- A step with no elapsed time on one of the two clocks never moves the reference: it is kept
    with its timestamps (frozen, or fresh away from the price), or re-stamped at the new clocks
    (open, or a price equal to the reference). Settles `secure_reference_frozen_and_zero_elapsed`
    for every reference, price and clock. Hypotheses: `r.refQ32 ≤ P_MAX_Q32` (every reference
    the step writes satisfies it) and clocks that do not go backwards (the caller passes the
    current slot and unix time). -/
theorem referenceStep_zero_elapsed (rate : Nat) (r : Secure.Reference) (p slot : Nat) (unix : Int)
    (mode : Secure.StepMode) (hr : r.refQ32 ≤ Secure.P_MAX_Q32) (hs : r.slot ≤ slot)
    (hu : r.unix ≤ unix) (hz : slot = r.slot ∨ unix = r.unix) :
    (Secure.referenceStepAt rate r p slot unix mode).refQ32 = r.refQ32 ∧
    (Secure.referenceStepAt rate r p slot unix mode).lifted = r.lifted ∧
    ((mode = .frozen ∨ (mode = .fresh ∧ p * 2 ^ 32 ≠ r.refQ32)) →
      (Secure.referenceStepAt rate r p slot unix mode).slot = r.slot ∧
      (Secure.referenceStepAt rate r p slot unix mode).unix = r.unix) ∧
    (¬ (mode = .frozen ∨ (mode = .fresh ∧ p * 2 ^ 32 ≠ r.refQ32)) →
      (Secure.referenceStepAt rate r p slot unix mode).slot = slot ∧
      (Secure.referenceStepAt rate r p slot unix mode).unix = unix) := by
  by_cases hf : mode = .frozen
  · subst hf
    rw [Secure.referenceStepAt_frozen]
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd (Or.inl rfl) h⟩
  · have hd : stepDelta rate r slot unix = 0 :=
      stepDelta_zero rate r slot unix (by omega)
    have hms : max r.slot slot = slot := Nat.max_eq_right hs
    have hmu : max r.unix unix = unix := Int.max_eq_right hu
    have hmin : min r.refQ32 Secure.P_MAX_Q32 = r.refQ32 := Nat.min_eq_left hr
    rw [referenceStepAt_unfold rate r p slot unix mode hf, hd, Nat.sub_zero, Nat.add_zero, hmin,
      hms, hmu]
    by_cases hpq : r.refQ32 ≤ p * 2 ^ 32 ∧ p * 2 ^ 32 ≤ r.refQ32
    · rw [ite_eq_left hpq]
      have he : p * 2 ^ 32 = r.refQ32 := by omega
      refine ⟨he, rfl, fun h => ?_, fun _ => ⟨rfl, rfl⟩⟩
      rcases h with h | h
      · exact absurd h hf
      · exact absurd he h.2
    · rw [ite_eq_right hpq]
      have hne : p * 2 ^ 32 ≠ r.refQ32 := by omega
      cases mode with
      | frozen => exact absurd rfl hf
      | fresh =>
        rw [ite_eq_left ⟨rfl, rfl⟩]
        exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd (Or.inr ⟨rfl, hne⟩) h⟩
      | «open» =>
        have hno : ¬ (0 = 0 ∧ Secure.StepMode.open = Secure.StepMode.fresh) := by
          intro h; cases h.2
        rw [ite_eq_right hno]
        refine ⟨?_, rfl, fun h => ?_, fun _ => ⟨rfl, rfl⟩⟩
        · show Secure.clampNat _ _ _ = _
          unfold Secure.clampNat; split <;> (try split) <;> omega
        · rcases h with h | ⟨h, _⟩ <;> cases h

/-- A non-frozen step with elapsed time moves the reference by exactly the allowed movement
    `stepDelta` toward a price outside the band, jumps to a price inside it, and re-stamps the
    clocks. With `referenceStepAt_props` (at most 1 %, never past the price) this settles
    `secure_reference_nonzero_elapsed_rate_and_step_cap_*`: their rate bound is `stepDelta` at the
    harness's elapsed times. Hypotheses: clocks that do not go backwards. -/
theorem referenceStep_moves_exactly (rate : Nat) (r : Secure.Reference) (p slot : Nat)
    (unix : Int) (mode : Secure.StepMode) (hf : mode ≠ .frozen) (hs : r.slot ≤ slot)
    (hu : r.unix ≤ unix) (hd : 0 < stepDelta rate r slot unix) :
    (Secure.referenceStepAt rate r p slot unix mode).slot = slot ∧
    (Secure.referenceStepAt rate r p slot unix mode).unix = unix ∧
    (Secure.referenceStepAt rate r p slot unix mode).lifted = r.lifted ∧
    (p * 2 ^ 32 < r.refQ32 - stepDelta rate r slot unix →
      (Secure.referenceStepAt rate r p slot unix mode).refQ32 = r.refQ32 - stepDelta rate r slot unix) ∧
    (r.refQ32 + stepDelta rate r slot unix ≤ Secure.P_MAX_Q32 →
      r.refQ32 + stepDelta rate r slot unix < p * 2 ^ 32 →
      (Secure.referenceStepAt rate r p slot unix mode).refQ32 = r.refQ32 + stepDelta rate r slot unix) ∧
    (r.refQ32 - stepDelta rate r slot unix ≤ p * 2 ^ 32 →
      p * 2 ^ 32 ≤ min (r.refQ32 + stepDelta rate r slot unix) Secure.P_MAX_Q32 →
      (Secure.referenceStepAt rate r p slot unix mode).refQ32 = p * 2 ^ 32) := by
  have hms : max r.slot slot = slot := Nat.max_eq_right hs
  have hmu : max r.unix unix = unix := Int.max_eq_right hu
  rw [referenceStepAt_unfold rate r p slot unix mode hf, hms, hmu]
  generalize stepDelta rate r slot unix = D at hd ⊢
  have hno : ¬ (D = 0 ∧ mode = .fresh) := fun h => by omega
  rw [ite_eq_right hno]
  by_cases hin : r.refQ32 - D ≤ p * 2 ^ 32 ∧ p * 2 ^ 32 ≤ min (r.refQ32 + D) Secure.P_MAX_Q32
  · rw [ite_eq_left hin]
    refine ⟨rfl, rfl, rfl, fun h => by omega, fun h1 h2 => by omega, fun _ _ => rfl⟩
  · rw [ite_eq_right hin]
    refine ⟨rfl, rfl, rfl, fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ hin⟩
    · show Secure.clampNat _ _ _ = _
      unfold Secure.clampNat; rw [ite_eq_left h]
    · show Secure.clampNat _ _ _ = _
      unfold Secure.clampNat
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega

/-! ## Long idle funding -/

/-- After 65535 idle slots at any capped funding rate (every rate `fundingRate` returns, see
    `Funding.fundingRate_props`), the funding settled by a position of any size is at most
    `|size| / 125 + 1` quote atoms: the cap (0.1 % per 9000 slots) over fewer than eight periods
    can never charge or pay more. Settles `funding_long_idle_pnl_bounded` for every `i64` size and
    `i64` premium (the harness checks `i16` sizes and `i32` premiums). -/
theorem funding_long_idle_pnl_bounded (size rate : Int) (s : Funding.IndexStep) (pnl : Int)
    (rem : Nat) (hr : -Funding.RATE_CAP ≤ rate ∧ rate ≤ Funding.RATE_CAP)
    (hs : Funding.indexStep 0 0 0 65535 rate = .ok s)
    (hp : Funding.fundingPnl size 0 s.index 0 = .ok (pnl, rem)) :
    pnl.natAbs ≤ size.natAbs / 125 + 1 := by
  have inv := Funding.indexStep_invariant 0 0 0 65535 rate s (by decide) hs
  have ex := Funding.fundingPnl_exact size 0 s.index 0 pnl rem (by unfold U64_MAX; decide) hp
  have hcap : Funding.RATE_CAP = 18446744073709550 := (Funding.rate_consts).2.2
  rw [hcap] at hr
  have hu : (U64_MAX : Nat) = 18446744073709551615 := rfl
  rw [hu] at ex
  have hI : s.index.natAbs * 125 ≤ 18446744073709551616 := by
    have h1 := inv.1
    have h2 := inv.2.2.2.2.2.1
    have h3 := inv.2.2.2.2.2.2
    have h4 := inv.2.1
    have h5 := inv.2.2.1
    have e : ((65535 : Nat) : Int) = 65535 := rfl
    rw [e] at h1 h2 h3
    omega
  have hM : (size * s.index).natAbs * 125 ≤ size.natAbs * 18446744073709551616 := by
    rw [Int.natAbs_mul, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hI
  have hM' := Int.ofNat_le.mpr hM
  rw [Int.natCast_mul, Int.natCast_mul] at hM'
  generalize size * s.index = M at hM' ex
  omega

end ColadaEngine.KaniSrc
