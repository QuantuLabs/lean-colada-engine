/-
  Proofs about `compose_confidence_bps` and `compose_dispersion_bps` (math.rs:221-256): the
  exact closed form, when each error is returned, the bounds of the result, monotonicity, and
  what the composed width guarantees about prices.
-/
import ColadaEngine.Spec.Compose
import ColadaEngine.Proofs.U256
import ColadaEngine.Proofs.Rounding
import ColadaEngine.Spec.Secure

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Compose

open ColadaEngine.Spec ColadaEngine.Lemmas

/-! ## The Rust vectors (`diff/sample/math.compose_*.jsonl`) -/

example : composeConfidenceBps 79228162514264337593543950337 18014398509481987 18446744073709551618 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 14068074 14066477 14071410 = .ok 3 := rfl
example : composeConfidenceBps 604462909807314587353090 604378546526113287340899 604471174271490241093688 = .ok 2 := rfl
example : composeConfidenceBps 1423 1423 10749 = .error .outOfEnvelope := rfl
example : composeConfidenceBps 18446744073709551617 0 340282366920938463463374607431768211455 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 3418 3417 6305097124393928161 = .error .invalidNarrowing := rfl
example : composeConfidenceBps 18446744073709551620 0 18446744073709551621 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 1298074214633706907132624082305027 18446744073709551619 9019060616859 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 62102212667581418915283855004519344542 62082695944555780505819592322242625704 62104739613083843289425915708254879997 = .ok 4 := rfl
example : composeConfidenceBps 340282366920938463463374607431768211454 340261529054011278009396446096346792703 340282366920938463463374607431768211455 = .ok 1 := rfl
example : composeConfidenceBps 18446744073709548 2767011611056432742401 692362594527199215450 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 4294967298 4294967299 4294967299 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 5377 1 5378 = .ok 9999 := rfl
example : composeConfidenceBps 48561 1 48562 = .ok 10000 := rfl
example : composeConfidenceBps 16797 16795 126876 = .ok 65535 := rfl
example : composeConfidenceBps 297575163367847927443936126206979267 297575163367847927443936126206979268 340282366920938463463374607431768211455 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 510 510 510 = .ok 0 := rfl
example : composeConfidenceBps 0 1 340282366920938463463374607431768211455 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 131 65617200065896901605296245434244 455004643429 = .error .invertedPriceBounds := rfl
example : composeConfidenceBps 221235997750550558458432059629637546746 221071387633176636911960011966222637858 221249617302246603186236691004891772155 = .ok 8 := rfl
example : composeDispersionBps 7677 1312 = .ok 9997 := rfl
example : composeDispersionBps 9997 3 = .error .outOfEnvelope := rfl
example : composeDispersionBps 3433 4889 = .error .outOfEnvelope := rfl
example : composeDispersionBps 16384 4998 = .error .outOfEnvelope := rfl
example : composeDispersionBps 2 5000 = .ok 5003 := rfl
example : composeDispersionBps 8288 934 = .ok 9997 := rfl
example : composeDispersionBps 3795 4495 = .ok 9996 := rfl
example : composeDispersionBps 882 8376 = .ok 9997 := rfl
example : composeDispersionBps 1 880 = .ok 882 := rfl
example : composeDispersionBps 10001 31728 = .error .outOfEnvelope := rfl
example : composeDispersionBps 2 5003 = .ok 5007 := rfl
example : composeDispersionBps 65534 20312 = .error .outOfEnvelope := rfl
example : composeDispersionBps 2830 5588 = .ok 10000 := rfl
example : composeDispersionBps 9021 515 = .error .outOfEnvelope := rfl
example : composeDispersionBps 2106 6517 = .ok 9996 := rfl
example : composeDispersionBps 8182 1002 = .error .outOfEnvelope := rfl
example : composeDispersionBps 4831 3487 = .error .outOfEnvelope := rfl
example : composeDispersionBps 7707 1292 = .ok 9995 := rfl
example : composeDispersionBps 4835 3480 = .ok 9998 := rfl
example : composeDispersionBps 6336 2241 = .ok 9997 := rfl

/-! ## `compose_confidence_bps` -/

/-- The band `[lower, upper]` is accepted: positive, and it contains `point`. -/
def Valid (point lower upper : Nat) : Prop := 0 < lower ∧ lower ≤ point ∧ point ≤ upper

instance (p l u : Nat) : Decidable (Valid p l u) := by unfold Valid; exact inferInstance

/-- The largest distance from `point` to a bound of the band. -/
def deviation (point lower upper : Nat) : Nat := max (point - lower) (upper - point)

/-- The band half-width in bps of `point`, rounded up. -/
def width (point lower upper : Nat) : Nat := ceilDiv (deviation point lower upper * BPS) point

private theorem dev_le {p l u : Nat} (hv : Valid p l u) : deviation p l u ≤ u :=
  Nat.max_le.mpr ⟨by unfold Valid at hv; omega, by omega⟩

private theorem scaled_lt {p l u : Nat} (hv : Valid p l u) (hu : u < 2 ^ 128) :
    deviation p l u * BPS < 2 ^ 256 :=
  calc deviation p l u * BPS ≤ u * BPS := Nat.mul_le_mul_right BPS (dev_le hv)
    _ < 2 ^ 128 * BPS := Nat.mul_lt_mul_of_pos_right hu (by unfold BPS; decide)
    _ ≤ 2 ^ 256 := by unfold BPS; decide

/-- Exact closed form. For an accepted band the result is the half-width
    `⌈max(point − lower, upper − point) · 10000 / point⌉` bps, refused with `InvalidNarrowing`
    from `2^64` bps and with `OutOfEnvelope` from `2^16` bps; any other band is refused with
    `InvertedPriceBounds` (a zero `point` included: it is never reported as `ZeroPrice`).
    Hypothesis: `upper` is a Rust `u128`, so below `2^128`. -/
theorem composeConfidenceBps_eq {p l u : Nat} (hu : u < 2 ^ 128) :
    composeConfidenceBps p l u =
      if Valid p l u then
        (if width p l u < 2 ^ 64 then
          (if width p l u < 2 ^ 16 then .ok (width p l u) else .error .outOfEnvelope)
         else .error .invalidNarrowing)
      else .error .invertedPriceBounds := by
  unfold composeConfidenceBps
  by_cases hv : Valid p l u
  · have hc : ¬ (p = 0 ∨ l = 0 ∨ l > p ∨ p > u) := by unfold Valid at hv; omega
    have h1 : l ≤ p := hv.2.1
    have h2 : p ≤ u := hv.2.2
    have hp : p ≠ 0 := by unfold Valid at hv; omega
    have hs := scaled_lt hv hu
    unfold deviation at hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_left_of_eq_true _ _ (eq_true hv)]
    simp only [subU128, h1, h2, ite_true, bind, Except.bind, pure, Except.pure, fromU128,
      checkedMulU64, hs, ColadaEngine.Proofs.divCeilBounded_eq _ _ hs, hp, ite_false, Spec.tryU64, toU16, width,
      deviation]
    by_cases h64 : ceilDiv (max (p - l) (u - p) * BPS) p < 2 ^ 64
    · simp only [h64, ite_true]; rfl
    · simp only [h64, ite_false]
  · have hc : p = 0 ∨ l = 0 ∨ l > p ∨ p > u := by unfold Valid at hv; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_right_of_eq_false _ _ (eq_false hv)]; rfl

/-- Accepted exactly when the band is valid and its half-width is below `2^16` bps; the
    value is then that half-width. -/
theorem composeConfidenceBps_ok_iff {p l u b : Nat} (hu : u < 2 ^ 128) :
    composeConfidenceBps p l u = .ok b ↔ Valid p l u ∧ width p l u < 2 ^ 16 ∧ b = width p l u := by
  rw [composeConfidenceBps_eq hu]
  by_cases hv : Valid p l u
  · by_cases h16 : width p l u < 2 ^ 16
    · have h64 : width p l u < 2 ^ 64 := by omega
      simp only [hv, h64, h16, ite_true, Except.ok.injEq, true_and]
      exact eq_comm
    · simp only [hv, h16, ite_true, false_and, and_false, iff_false]
      split <;> simp
  · simp only [hv, ite_false, false_and, iff_false]; simp

/-- `InvertedPriceBounds` is returned exactly when the band is not valid: a zero bound, or a
    `point` outside `[lower, upper]`. -/
theorem composeConfidenceBps_inverted_iff {p l u : Nat} (hu : u < 2 ^ 128) :
    composeConfidenceBps p l u = .error .invertedPriceBounds ↔ ¬ Valid p l u := by
  rw [composeConfidenceBps_eq hu]
  by_cases hv : Valid p l u <;> simp only [hv, ite_true, ite_false, not_true, not_false_eq_true,
    iff_true]
  split
  · split <;> simp
  · simp

/-- `InvalidNarrowing` is returned exactly when the band is valid and its half-width is
    `2^64` bps or more (a `point` far below `upper`). -/
theorem composeConfidenceBps_narrowing_iff {p l u : Nat} (hu : u < 2 ^ 128) :
    composeConfidenceBps p l u = .error .invalidNarrowing ↔ Valid p l u ∧ 2 ^ 64 ≤ width p l u := by
  rw [composeConfidenceBps_eq hu]
  by_cases hv : Valid p l u <;> simp only [hv, ite_true, ite_false, true_and, false_and]
  · by_cases h64 : width p l u < 2 ^ 64
    · have : ¬ 2 ^ 64 ≤ width p l u := by omega
      simp only [h64, ite_true, this, iff_false]; split <;> simp
    · have : 2 ^ 64 ≤ width p l u := by omega
      simp only [h64, ite_false, this]
  · simp

/-- `OutOfEnvelope` is returned exactly when the band is valid and its half-width is between
    `2^16` and `2^64 − 1` bps. -/
theorem composeConfidenceBps_envelope_iff {p l u : Nat} (hu : u < 2 ^ 128) :
    composeConfidenceBps p l u = .error .outOfEnvelope ↔
      Valid p l u ∧ 2 ^ 16 ≤ width p l u ∧ width p l u < 2 ^ 64 := by
  rw [composeConfidenceBps_eq hu]
  by_cases hv : Valid p l u <;> simp only [hv, ite_true, ite_false, true_and, false_and]
  · by_cases h64 : width p l u < 2 ^ 64 <;> by_cases h16 : width p l u < 2 ^ 16 <;>
      simp only [h64, h16, ite_true, ite_false, and_true, and_false] <;> (try simp) <;> omega
  · simp

/-- No other error: `ZeroPrice`, `U256Overflow`, `U256Underflow`, `ZeroDenominator` and the
    rest are never returned (the subtractions, the product and the division cannot fail). -/
theorem composeConfidenceBps_error_cases {p l u : Nat} {e : MathError} (hu : u < 2 ^ 128)
    (h : composeConfidenceBps p l u = .error e) :
    e = .invertedPriceBounds ∨ e = .invalidNarrowing ∨ e = .outOfEnvelope := by
  rw [composeConfidenceBps_eq hu] at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h; simp
    · cases h; simp
  · cases h; simp

/-- What the result means. When accepted with `b` bps, the band `point · (1 ± b/10000)`
    contains both quoted bounds: nobody relying on `b` sees a price outside it. -/
theorem composeConfidenceBps_covers {p l u b : Nat} (hu : u < 2 ^ 128)
    (h : composeConfidenceBps p l u = .ok b) :
    p * BPS ≤ l * BPS + b * p ∧ u * BPS ≤ p * BPS + b * p := by
  obtain ⟨hv, -, rfl⟩ := (composeConfidenceBps_ok_iff hu).1 h
  have hp : 0 < p := by unfold Valid at hv; omega
  have hb := (ceil_le_iff _ _ _ hp).1 (Nat.le_refl (width p l u))
  have hd1 : p - l ≤ deviation p l u := Nat.le_max_left _ _
  have hd2 : u - p ≤ deviation p l u := Nat.le_max_right _ _
  have m1 := Nat.mul_le_mul_right BPS hd1
  have m2 := Nat.mul_le_mul_right BPS hd2
  rw [Nat.sub_mul] at m1 m2
  unfold Valid at hv
  have e1 : l * BPS ≤ p * BPS := Nat.mul_le_mul_right BPS hv.2.1
  have e2 : p * BPS ≤ u * BPS := Nat.mul_le_mul_right BPS hv.2.2
  constructor <;> omega

/-- The result is the tightest such width: any `c` bps whose band `point · (1 ± c/10000)`
    contains both bounds is at least `b`. The rounding never overstates by a whole bps. -/
theorem composeConfidenceBps_least {p l u b c : Nat} (hu : u < 2 ^ 128)
    (h : composeConfidenceBps p l u = .ok b)
    (hlo : p * BPS ≤ l * BPS + c * p) (hhi : u * BPS ≤ p * BPS + c * p) : b ≤ c := by
  obtain ⟨hv, -, rfl⟩ := (composeConfidenceBps_ok_iff hu).1 h
  have hp : 0 < p := by unfold Valid at hv; omega
  unfold width
  rw [ceil_le_iff _ _ _ hp]
  unfold deviation
  rcases Nat.le_total (p - l) (u - p) with hm | hm
  · rw [Nat.max_eq_right hm, Nat.sub_mul]; omega
  · rw [Nat.max_eq_left hm, Nat.sub_mul]; omega

/-- Zero bps exactly for a degenerate band `lower = point = upper`; any real spread costs at
    least one bps. -/
theorem composeConfidenceBps_zero_iff {p l u b : Nat} (hu : u < 2 ^ 128)
    (h : composeConfidenceBps p l u = .ok b) : b = 0 ↔ l = p ∧ p = u := by
  obtain ⟨hv, -, rfl⟩ := (composeConfidenceBps_ok_iff hu).1 h
  have hp : 0 < p := by unfold Valid at hv; omega
  unfold Valid at hv
  rw [← Nat.le_zero, width, ceil_le_iff _ _ _ hp, Nat.zero_mul, Nat.le_zero, Nat.mul_eq_zero]
  unfold deviation BPS
  constructor
  · intro h'
    rcases h' with h' | h'
    · have := Nat.le_max_left (p - l) (u - p); have := Nat.le_max_right (p - l) (u - p); omega
    · omega
  · intro ⟨h1, h2⟩; left; subst h1; subst h2; simp

/-- At most 100 % (10000 bps) exactly when `upper ≤ 2 · point`: the lower side can never push
    the width past 100 %. -/
theorem composeConfidenceBps_le_bps_iff {p l u b : Nat} (hu : u < 2 ^ 128)
    (h : composeConfidenceBps p l u = .ok b) : b ≤ BPS ↔ u ≤ 2 * p := by
  obtain ⟨hv, -, rfl⟩ := (composeConfidenceBps_ok_iff hu).1 h
  have hp : 0 < p := by unfold Valid at hv; omega
  unfold Valid at hv
  rw [width, ceil_le_iff _ _ _ hp, Nat.mul_comm BPS p]
  rw [Nat.mul_le_mul_right_iff (by unfold BPS; decide)]
  unfold deviation
  rcases Nat.le_total (p - l) (u - p) with hm | hm
  · rw [Nat.max_eq_right hm]; omega
  · rw [Nat.max_eq_left hm]; omega

/-- Monotonicity: narrowing the band around the same `point` never increases the width, and
    never turns an accepted width into an error. -/
theorem composeConfidenceBps_mono {p l u l' u' b' : Nat} (hu' : u' < 2 ^ 128)
    (hl : 0 < l) (hll : l' ≤ l) (hlp : l ≤ p) (hpu : p ≤ u) (huu : u ≤ u')
    (h' : composeConfidenceBps p l' u' = .ok b') :
    ∃ b, composeConfidenceBps p l u = .ok b ∧ b ≤ b' := by
  obtain ⟨-, h16, rfl⟩ := (composeConfidenceBps_ok_iff hu').1 h'
  have hu : u < 2 ^ 128 := by omega
  have hv : Valid p l u := ⟨hl, hlp, hpu⟩
  have hd : deviation p l u ≤ deviation p l' u' :=
    Nat.max_le.mpr ⟨Nat.le_trans (by omega) (Nat.le_max_left _ _),
      Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
  have hw : width p l u ≤ width p l' u' :=
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right BPS hd; omega)
  exact ⟨width p l u, (composeConfidenceBps_ok_iff hu).2 ⟨hv, by omega, rfl⟩, hw⟩

/-- The width is not monotone in `point`: moving `point` inside a fixed band `[100, 200]`
    gives 10000, then 3334, then 5000 bps. -/
example : composeConfidenceBps 100 100 200 = .ok 10000 ∧ composeConfidenceBps 150 100 200 = .ok 3334 ∧
    composeConfidenceBps 200 100 200 = .ok 5000 := ⟨rfl, rfl, rfl⟩

/-! ## `compose_dispersion_bps` -/

/-- The composed width before the envelope check. -/
def stacked (l r : Nat) : Nat := l + r + ceilDiv (l * r) BPS

private theorem lr_lt {l r : Nat} (hl : l < 2 ^ 16) (hr : r < 2 ^ 16) : l * r ≤ 65535 * 65535 :=
  Nat.mul_le_mul (by omega) (by omega)

/-- Exact closed form: `left + right + ⌈left · right / 10000⌉`, refused with `OutOfEnvelope`
    above 10000 bps. Hypothesis: both inputs are Rust `u16`. -/
theorem composeDispersionBps_eq {l r : Nat} (hl : l < 2 ^ 16) (hr : r < 2 ^ 16) :
    composeDispersionBps l r =
      if stacked l r ≤ BPS then .ok (stacked l r) else .error .outOfEnvelope := by
  have hlr := lr_lt hl hr
  unfold composeDispersionBps stacked
  simp only [checkedU64, bind, Except.bind, pure, Except.pure]
  have a1 : l * r < 2 ^ 64 := by omega
  have a2 : l * r + (BPS - 1) < 2 ^ 64 := by unfold BPS; omega
  have a3 : l + r < 2 ^ 64 := by omega
  have a4 : l + r + (l * r + (BPS - 1)) / BPS < 2 ^ 64 := by
    have := Nat.div_le_self (l * r + (BPS - 1)) BPS; unfold BPS at *; omega
  have e : (l * r + (BPS - 1)) / BPS = ceilDiv (l * r) BPS := by unfold ceilDiv BPS; rfl
  simp only [a1, a2, a3, ite_true, e]
  have a4' : l + r + ceilDiv (l * r) BPS < 2 ^ 64 := e ▸ a4
  simp only [a4', ite_true]
  by_cases hv : l + r + ceilDiv (l * r) BPS ≤ BPS
  · simp only [Nat.not_lt.2 hv, ite_false, hv, ite_true, gt_iff_lt]
  · simp only [gt_iff_lt, Nat.lt_of_not_le hv, ite_true, hv, ite_false]; rfl

/-- `OutOfEnvelope` is the only error, returned exactly when the stacked width exceeds 100 %;
    the `U256Overflow` exits of the Rust are unreachable for `u16` inputs. -/
theorem composeDispersionBps_error_iff {l r : Nat} {e : MathError} (hl : l < 2 ^ 16) (hr : r < 2 ^ 16) :
    composeDispersionBps l r = .error e ↔ e = .outOfEnvelope ∧ BPS < stacked l r := by
  rw [composeDispersionBps_eq hl hr]
  by_cases hv : stacked l r ≤ BPS
  · simp only [hv, ite_true]; constructor
    · intro h; cases h
    · intro h; omega
  · simp only [hv, ite_false, Except.error.injEq]; constructor
    · intro h; exact ⟨h.symm, by omega⟩
    · intro h; exact h.1.symm

/-- Symmetric: the order in which two dispersions are stacked does not matter (any inputs). -/
theorem composeDispersionBps_comm (l r : Nat) : composeDispersionBps l r = composeDispersionBps r l := by
  unfold composeDispersionBps; rw [Nat.mul_comm l r, Nat.add_comm l r]

/-- Zero is neutral: stacking with a zero dispersion returns the other one unchanged (when it
    is at most 100 %). -/
theorem composeDispersionBps_zero_left {r : Nat} (hr : r ≤ BPS) : composeDispersionBps 0 r = .ok r := by
  have : r < 2 ^ 16 := by unfold BPS at hr; omega
  rw [composeDispersionBps_eq (by decide) this]
  have hs : stacked 0 r = r := by unfold stacked ceilDiv BPS; simp
  rw [hs, ite_eq_left_of_eq_true _ _ (eq_true hr)]

/-- Never less conservative than either input, nor than their sum: the composed width is at
    least `left + right`, and at most 100 %. -/
theorem composeDispersionBps_ge {l r v : Nat} (hl : l < 2 ^ 16) (hr : r < 2 ^ 16)
    (h : composeDispersionBps l r = .ok v) : l + r ≤ v ∧ v ≤ BPS := by
  rw [composeDispersionBps_eq hl hr] at h
  split at h
  · cases h; unfold stacked at *; constructor <;> omega
  · cases h

/-- Exact multiplicative meaning: `1 + v/10000` is the smallest whole-bps factor at least
    `(1 + left/10000)(1 + right/10000)`. -/
theorem composeDispersionBps_product {l r v : Nat} (hl : l < 2 ^ 16) (hr : r < 2 ^ 16)
    (h : composeDispersionBps l r = .ok v) :
    (BPS + l) * (BPS + r) ≤ BPS * (BPS + v) ∧ BPS * (BPS + v) < (BPS + l) * (BPS + r) + BPS := by
  rw [composeDispersionBps_eq hl hr] at h
  split at h
  · cases h
    have ⟨c1, c2⟩ := ceil_bounds (l * r) BPS (by unfold BPS; decide)
    unfold stacked at *
    generalize ceilDiv (l * r) BPS = c at *
    generalize BPS = B at *
    have e1 : (B + l) * (B + r) = B * B + B * l + B * r + l * r := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm l B]; omega
    have e2 : B * (B + (l + r + c)) = B * B + B * l + B * r + B * c := by
      simp only [Nat.mul_add]; omega
    rw [Nat.mul_comm c B] at c1 c2
    rw [e1, e2]
    constructor <;> omega
  · cases h

/-- What the composition means for prices: if `x` is within `left` bps above `y`, and `y`
    within `right` bps above `z`, then `x` is within the composed `v` bps above `z`. Stacking
    two bounds through `compose_dispersion_bps` never lets a price escape the composed band. -/
theorem composeDispersionBps_chain {l r v x y z : Nat} (hl : l < 2 ^ 16) (hr : r < 2 ^ 16)
    (h : composeDispersionBps l r = .ok v)
    (hxy : x * BPS ≤ y * (BPS + l)) (hyz : y * BPS ≤ z * (BPS + r)) :
    x * BPS ≤ z * (BPS + v) := by
  obtain ⟨hp, -⟩ := composeDispersionBps_product hl hr h
  apply Nat.le_of_mul_le_mul_right (c := BPS) _ (by unfold BPS; decide)
  calc x * BPS * BPS ≤ y * (BPS + l) * BPS := Nat.mul_le_mul_right _ hxy
    _ = y * BPS * (BPS + l) := by rw [Nat.mul_assoc, Nat.mul_comm (BPS + l), ← Nat.mul_assoc]
    _ ≤ z * (BPS + r) * (BPS + l) := Nat.mul_le_mul_right _ hyz
    _ = z * ((BPS + l) * (BPS + r)) := by rw [Nat.mul_assoc, Nat.mul_comm (BPS + r)]
    _ ≤ z * (BPS * (BPS + v)) := Nat.mul_le_mul_left _ hp
    _ = z * (BPS + v) * BPS := by rw [Nat.mul_comm BPS, Nat.mul_assoc]

/-- The same on the way down: if `x` is at most `left` bps below `y`, and `y` at most `right`
    bps below `z`, then `x` is at most the composed `v` bps below `z`. A lower price bound
    built by stacking the two dispersions is never above the true worst case. -/
theorem composeDispersionBps_chain_down {l r v x y z : Nat} (hl : l < 2 ^ 16) (hr : r < 2 ^ 16)
    (h : composeDispersionBps l r = .ok v)
    (hxy : y * (BPS - l) ≤ x * BPS) (hyz : z * (BPS - r) ≤ y * BPS) :
    z * (BPS - v) ≤ x * BPS := by
  obtain ⟨hge, hle⟩ := composeDispersionBps_ge hl hr h
  have hB : 0 < BPS := by unfold BPS; decide
  generalize BPS = B at *
  have key : (B - v) * B ≤ (B - r) * (B - l) := by
    rw [Nat.mul_sub (B - r), Nat.sub_mul, Nat.sub_mul, Nat.sub_mul, Nat.mul_comm r l]
    have h1 : l * B + r * B ≤ v * B := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hge
    have h2 : l * r ≤ B * l := by rw [Nat.mul_comm B l]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : B * l = l * B := Nat.mul_comm _ _
    omega
  apply Nat.le_of_mul_le_mul_right (c := B) _ hB
  calc z * (B - v) * B = z * ((B - v) * B) := Nat.mul_assoc _ _ _
    _ ≤ z * ((B - r) * (B - l)) := Nat.mul_le_mul_left _ key
    _ = z * (B - r) * (B - l) := (Nat.mul_assoc _ _ _).symm
    _ ≤ y * B * (B - l) := Nat.mul_le_mul_right _ hyz
    _ = y * (B - l) * B := by rw [Nat.mul_assoc, Nat.mul_comm B, ← Nat.mul_assoc]
    _ ≤ x * B * B := Nat.mul_le_mul_right _ hxy

/-- Monotone in both inputs: a wider input never yields a narrower composed width, and if the
    wider pair is accepted so is the narrower one. -/
theorem composeDispersionBps_mono {l r l' r' v' : Nat} (hl' : l' < 2 ^ 16) (hr' : r' < 2 ^ 16)
    (hll : l ≤ l') (hrr : r ≤ r') (h' : composeDispersionBps l' r' = .ok v') :
    ∃ v, composeDispersionBps l r = .ok v ∧ v ≤ v' := by
  have hl : l < 2 ^ 16 := by omega
  have hr : r < 2 ^ 16 := by omega
  rw [composeDispersionBps_eq hl' hr'] at h'
  split at h'
  · cases h'
    have hc : ceilDiv (l * r) BPS ≤ ceilDiv (l' * r') BPS :=
      Nat.div_le_div_right (by have := Nat.mul_le_mul hll hrr; omega)
    have hs : stacked l r ≤ stacked l' r' := by unfold stacked; omega
    refine ⟨stacked l r, ?_, hs⟩
    rw [composeDispersionBps_eq hl hr, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · cases h'

/-! ## Confidence and the open breaker -/

/-- The distance between the oracle price `p` (in Q32) and the reference, as the breaker of
    `secure_breaker_allows_open_sides` (math.rs:633) computes it. -/
def breakerDiff (p refQ32 : Nat) : Nat :=
  if p * 2 ^ 32 ≤ refQ32 then refQ32 - p * 2 ^ 32 else p * 2 ^ 32 - refQ32

/-- The open breaker and the composed confidence agree exactly: an open is allowed (either
    side) exactly when the band `reference ± |price − reference|`, composed by
    `compose_confidence_bps`, is at most 500 bps wide. No price the confidence calls within
    5 % is refused, and none it calls wider is let through.
    Hypotheses: `diff < reference` (a distance of at least the reference makes the band's
    lower bound 0, which `compose_confidence_bps` refuses and the breaker refuses too, see
    `breaker_refuses_far`), and `reference + diff < 2^128` (both bounds are `u128`). -/
theorem breaker_iff_confidence {p r : Nat} (buy : Bool) (hd : breakerDiff p r < r)
    (hu : r + breakerDiff p r < 2 ^ 128) :
    Secure.breakerAllowsOpen p r buy = true ↔
      ∃ b, composeConfidenceBps r (r - breakerDiff p r) (r + breakerDiff p r) = .ok b ∧
        b ≤ Secure.BREAKER_BPS := by
  have hr : 0 < r := by omega
  have hb : Secure.breakerAllowsOpen p r buy = true ↔ breakerDiff p r * 10000 ≤ 500 * r := by
    unfold Secure.breakerAllowsOpen Secure.breakerAllowsOpenSides Secure.BREAKER_BOTH_SIDES
      Secure.BREAKER_BPS breakerDiff
    simp
  rw [hb]
  generalize breakerDiff p r = x at *
  have hv : Valid r (r - x) (r + x) := ⟨by omega, by omega, by omega⟩
  have hw : width r (r - x) (r + x) = ceilDiv (x * BPS) r := by
    unfold width deviation
    rw [show r - (r - x) = x by omega, show r + x - r = x by omega, Nat.max_self]
  have hc := ceil_le_iff (x * BPS) r 500 hr
  unfold BPS at hc hw
  constructor
  · intro h
    refine ⟨width r (r - x) (r + x), (composeConfidenceBps_ok_iff hu).2 ⟨hv, ?_, rfl⟩, ?_⟩
    · rw [hw]; have := hc.2 (by omega); omega
    · rw [hw]; unfold Secure.BREAKER_BPS; exact hc.2 (by omega)
  · intro ⟨b, h, hb5⟩
    obtain ⟨-, -, rfl⟩ := (composeConfidenceBps_ok_iff hu).1 h
    rw [hw] at hb5
    unfold Secure.BREAKER_BPS at hb5
    have := hc.1 hb5
    omega

/-- A price at least one full reference away from the reference is always refused by the
    breaker (and its band has a zero lower bound, refused by `compose_confidence_bps`). -/
theorem breaker_refuses_far {p r : Nat} (buy : Bool) (hr : 0 < r) (hd : r ≤ breakerDiff p r) :
    Secure.breakerAllowsOpen p r buy = false ∧
      composeConfidenceBps r (r - breakerDiff p r) (r + breakerDiff p r) =
        .error .invertedPriceBounds := by
  constructor
  · have : ¬ breakerDiff p r * 10000 ≤ 500 * r := by omega
    unfold breakerDiff at this
    unfold Secure.breakerAllowsOpen Secure.breakerAllowsOpenSides Secure.BREAKER_BOTH_SIDES
      Secure.BREAKER_BPS
    simp only [Bool.not_true, Bool.false_and, Bool.or_false, decide_eq_false_iff_not]
    exact this
  · unfold composeConfidenceBps
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rfl

end ColadaEngine.Compose
