/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.SecureCandidateM

/-!
# The secure reference step and the open breaker on every input

`RealSpec.SecureCandidateM` states the reference step (`secure_reference_step_at`, `secure.rs:41`
under programs/engine/src, program commit 5b65de6c, and `secure_reference_step`, `:31`) and the
open breaker (`secure_breaker_allows_open_sides`, `:118`, and `secure_breaker_allows_open`, `:114`)
over unbounded integers. The Rust computes on `u128` with overflow checks and calls `Ord::clamp`,
which stops when its lower bound is above its upper bound. `stepAtTotal` and `breakerSidesTotal`
follow the Rust's order of evaluation and give, for every input, the result or the way the
function stops. Inside the premises of the unbounded statements (a rate below `2^55` and a
reference price at most `P_MAX_Q32` for the step, a reference price below `2^114` for the
breaker) they equal them (`stepAtTotal_of_le`, `breakerSidesTotal_of_lt`).

Integers only; no extracted code. The step's lower bound `ref_q32 - delta` never goes below zero
(`delta` is at most 1 % of the reference), so the specification has no stop for it.
-/

@[expose] public section

namespace RealSpec.SecureStepTotal
open RealSpec.SecureCandidateM

/-- How the step or the breaker stops without returning: a `u128` multiplication or addition
    whose result is above `u128::MAX` (`integerOverflow`), or `Ord::clamp` called with its lower
    bound above its upper bound (`clampBounds`, Rust's `assert!(min <= max)` in `clamp`). -/
inductive StepStop where
  | integerOverflow
  | clampBounds
deriving DecidableEq, Repr

/-- `u128::MAX`. -/
def U128_MAX : Nat := 2 ^ 128 - 1

/-- `secure_reference_step_at` (`secure.rs:41-71`) on every input, in the order of the Rust: a
    frozen step keeps the reference; otherwise `rate * min(du, ds)`, `ref_q32 * num` and
    `ref_q32 + delta` stop when above `u128::MAX`; a zero `delta` keeps the reference; a price
    inside `[lo, hi]` is taken; otherwise `clamp` stops when `hi < lo` and returns the price
    clamped into `[lo, hi]` when `lo ≤ hi`. -/
def stepAtTotal (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode) :
    Except StepStop Reference :=
  if mode = .frozen then .ok r else
    let du := (max (max I64_MIN (min I64_MAX (unix - r.unix))) 0).toNat * 1000
    let ds := (slot - r.slot) * SLOT_MS
    if U128_MAX < rate * min du ds then .error .integerOverflow else
    let num := min (rate * min du ds) (STEP_CAP_BPS * HOUR_MS)
    if U128_MAX < r.refQ32 * num then .error .integerOverflow else
    let delta := r.refQ32 * num / (10000 * HOUR_MS)
    if U128_MAX < r.refQ32 + delta then .error .integerOverflow else
    let lo := r.refQ32 - delta
    let hi := min (r.refQ32 + delta) P_MAX_Q32
    let pq := p * 2 ^ 32
    let moveTo := fun (x : Nat) => (⟨r.lifted, x, max r.slot slot, max r.unix unix⟩ : Reference)
    if delta = 0 then .ok r
    else if lo ≤ pq ∧ pq ≤ hi then .ok (moveTo pq)
    else if hi < lo then .error .clampBounds
    else .ok (moveTo (clampNat pq lo hi))

/-- `secure_reference_step` (`secure.rs:31-39`) on every input: the step at 2 % per hour. -/
def stepTotal (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode) :
    Except StepStop Reference :=
  stepAtTotal RATE_BPS_PER_HOUR r p slot unix mode

/-- `secure_breaker_allows_open_sides` (`secure.rs:118-122`) on every input: the products
    `|pq - ref_q32| * 10_000` and `SECURE_BREAKER_BPS * ref_q32`, in this order, stop when above
    `u128::MAX`; otherwise the answer of `breakerAllowsOpenSides`. -/
def breakerSidesTotal (p refQ32 : Nat) (buy bothSides : Bool) : Except StepStop Bool :=
  let pq := p * 2 ^ 32
  let diff := if pq ≤ refQ32 then refQ32 - pq else pq - refQ32
  if U128_MAX < diff * 10000 then .error .integerOverflow
  else if U128_MAX < BREAKER_BPS * refQ32 then .error .integerOverflow
  else .ok (breakerAllowsOpenSides p refQ32 buy bothSides)

/-- `secure_breaker_allows_open` (`secure.rs:114-116`) on every input: both sides guarded. -/
def breakerTotal (p refQ32 : Nat) (buy : Bool) : Except StepStop Bool :=
  breakerSidesTotal p refQ32 buy BREAKER_BOTH_SIDES

/-- `|p · 2^32 - refQ32|`, the distance the breaker multiplies by `10_000`. -/
def breakerDiff (p refQ32 : Nat) : Nat :=
  if p * 2 ^ 32 ≤ refQ32 then refQ32 - p * 2 ^ 32 else p * 2 ^ 32 - refQ32

/-- `breakerSidesTotal` with its distance named. -/
theorem breakerSidesTotal_eq (p refQ32 : Nat) (buy bothSides : Bool) :
    breakerSidesTotal p refQ32 buy bothSides =
      if U128_MAX < breakerDiff p refQ32 * 10000 then .error .integerOverflow
      else if U128_MAX < BREAKER_BPS * refQ32 then .error .integerOverflow
      else .ok (breakerAllowsOpenSides p refQ32 buy bothSides) := rfl

/-- The clipped elapsed unix time of a step is at most `2^63 - 1` seconds. -/
theorem clip_toNat_le (x : Int) : (max (max I64_MIN (min I64_MAX x)) 0).toNat ≤ 2 ^ 63 - 1 := by
  have h1 : min I64_MAX x ≤ I64_MAX := Int.min_le_left _ _
  have h2 : max I64_MIN (min I64_MAX x) ≤ I64_MAX :=
    Int.max_le.2 ⟨by simp only [I64_MIN, I64_MAX]; omega, h1⟩
  have h3 : max (max I64_MIN (min I64_MAX x)) 0 ≤ I64_MAX :=
    Int.max_le.2 ⟨h2, by simp only [I64_MAX]; omega⟩
  have h4 : I64_MAX = ((2 ^ 63 - 1 : Nat) : Int) := by simp only [I64_MAX]; omega
  rw [h4] at h3
  exact Int.toNat_le.2 h3

/-- An `if` between two `Except.ok` values is `Except.ok` of the `if`. -/
theorem ite_ok {α ε : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (Except.ok a : Except ε α) else .ok b) = .ok (if c then a else b) := by
  by_cases h : c <;> simp only [h, ↓reduceIte]

/-- For a rate below `2^55` and a reference price at most `P_MAX_Q32`, `stepAtTotal` returns the
    reference of `candidateStepAt`: no product or sum leaves `u128` and `lo ≤ hi`. -/
theorem stepAtTotal_of_le {rate : Nat} {r : Reference} {p slot : Nat} {unix : Int}
    {mode : StepMode} (hrate : rate < 2 ^ 55) (hr : r.refQ32 ≤ P_MAX_Q32) :
    stepAtTotal rate r p slot unix mode = .ok (candidateStepAt rate r p slot unix mode) := by
  unfold stepAtTotal candidateStepAt
  by_cases hf : mode = .frozen
  · simp only [hf, ↓reduceIte]
  · simp only [hf, ↓reduceIte]
    have hx := clip_toNat_le (unix - r.unix)
    generalize (max (max I64_MIN (min I64_MAX (unix - r.unix))) 0).toNat = x at hx ⊢
    generalize (slot - r.slot) * SLOT_MS = ds
    have hP : P_MAX_Q32 = (2 ^ 64 - 1) * 2 ^ 32 := rfl
    have hm : min (x * 1000) ds ≤ (2 ^ 63 - 1) * 1000 :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_right _ hx)
    have hrm : rate * min (x * 1000) ds ≤ (2 ^ 55 - 1) * ((2 ^ 63 - 1) * 1000) :=
      Nat.mul_le_mul (by omega) hm
    have h1 : ¬ U128_MAX < rate * min (x * 1000) ds := by
      simp only [U128_MAX]; omega
    simp only [h1, ↓reduceIte]
    generalize hn : min (rate * min (x * 1000) ds) (STEP_CAP_BPS * HOUR_MS) = num
    have hnum : num ≤ 360000000 := by
      rw [← hn]
      exact Nat.le_trans (Nat.min_le_right _ _) (by simp only [STEP_CAP_BPS, HOUR_MS]; omega)
    have hrn : r.refQ32 * num ≤ (2 ^ 64 - 1) * 2 ^ 32 * 360000000 := by
      rw [← hP]; exact Nat.mul_le_mul hr hnum
    have h2 : ¬ U128_MAX < r.refQ32 * num := by
      simp only [U128_MAX]; omega
    simp only [h2, ↓reduceIte]
    have hd : r.refQ32 * num / (10000 * HOUR_MS) ≤ r.refQ32 := by
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm (10000 * HOUR_MS)]
      exact Nat.mul_le_mul_left _ (Nat.le_trans hnum (by simp only [HOUR_MS]; omega))
    generalize r.refQ32 * num / (10000 * HOUR_MS) = delta at hd ⊢
    have h3 : ¬ U128_MAX < r.refQ32 + delta := by
      simp only [U128_MAX]; omega
    simp only [h3, ↓reduceIte]
    have h4 : ¬ min (r.refQ32 + delta) P_MAX_Q32 < r.refQ32 - delta := by
      rw [Nat.min_def]; split <;> omega
    by_cases hz : delta = 0
    · simp only [hz, ↓reduceIte]
    · simp only [hz, ↓reduceIte, h4]
      exact ite_ok _ _ _

/-- `breakerSidesTotal` when `|p · 2^32 - refQ32| * 10_000` is above `U128_MAX`: overflow. -/
theorem breakerSidesTotal_out1 {p refQ32 : Nat} {buy bothSides : Bool}
    (h : U128_MAX < breakerDiff p refQ32 * 10000) :
    breakerSidesTotal p refQ32 buy bothSides = .error .integerOverflow := by
  rw [breakerSidesTotal_eq]
  simp only [h, ↓reduceIte]

/-- `breakerSidesTotal` when the first product fits and `BREAKER_BPS * refQ32` is above
    `U128_MAX`: overflow. -/
theorem breakerSidesTotal_out2 {p refQ32 : Nat} {buy bothSides : Bool}
    (h1 : breakerDiff p refQ32 * 10000 ≤ U128_MAX) (h2 : U128_MAX < BREAKER_BPS * refQ32) :
    breakerSidesTotal p refQ32 buy bothSides = .error .integerOverflow := by
  have h1' : ¬ U128_MAX < breakerDiff p refQ32 * 10000 := Nat.not_lt.mpr h1
  rw [breakerSidesTotal_eq]
  simp only [h1', h2, ↓reduceIte]

/-- `breakerSidesTotal` when neither product leaves `u128`: the answer of
    `breakerAllowsOpenSides`. -/
theorem breakerSidesTotal_fit {p refQ32 : Nat} {buy bothSides : Bool}
    (h1 : breakerDiff p refQ32 * 10000 ≤ U128_MAX) (h2 : BREAKER_BPS * refQ32 ≤ U128_MAX) :
    breakerSidesTotal p refQ32 buy bothSides =
      .ok (breakerAllowsOpenSides p refQ32 buy bothSides) := by
  have h1' : ¬ U128_MAX < breakerDiff p refQ32 * 10000 := Nat.not_lt.mpr h1
  have h2' : ¬ U128_MAX < BREAKER_BPS * refQ32 := Nat.not_lt.mpr h2
  rw [breakerSidesTotal_eq]
  simp only [h1', h2', ↓reduceIte]

/-- For a `u64` price and a reference price below `2^114`, `breakerSidesTotal` returns the answer
    of `breakerAllowsOpenSides`: neither product leaves `u128`. -/
theorem breakerSidesTotal_of_lt {p refQ32 : Nat} {buy bothSides : Bool} (hp : p ≤ 2 ^ 64 - 1)
    (hr : refQ32 < 2 ^ 114) :
    breakerSidesTotal p refQ32 buy bothSides =
      .ok (breakerAllowsOpenSides p refQ32 buy bothSides) := by
  rw [breakerSidesTotal_eq]
  have hpq : p * 2 ^ 32 ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ hp
  have hd : breakerDiff p refQ32 < 2 ^ 114 := by
    unfold breakerDiff; split <;> omega
  generalize breakerDiff p refQ32 = d at hd ⊢
  have h1 : ¬ U128_MAX < d * 10000 := by simp only [U128_MAX]; omega
  have h2 : ¬ U128_MAX < BREAKER_BPS * refQ32 := by simp only [U128_MAX, BREAKER_BPS]; omega
  simp only [h1, h2, ↓reduceIte]

/-- For a `u64` price and a reference price below `2^114`, `breakerTotal` returns the answer of
    `breakerAllowsOpen`. -/
theorem breakerTotal_of_lt {p refQ32 : Nat} {buy : Bool} (hp : p ≤ 2 ^ 64 - 1)
    (hr : refQ32 < 2 ^ 114) :
    breakerTotal p refQ32 buy = .ok (breakerAllowsOpen p refQ32 buy) :=
  breakerSidesTotal_of_lt hp hr

/-- `stepTotal` inside the premise: the reference of `candidateStep`. -/
theorem stepTotal_of_le {r : Reference} {p slot : Nat} {unix : Int} {mode : StepMode}
    (hr : r.refQ32 ≤ P_MAX_Q32) :
    stepTotal r p slot unix mode = .ok (candidateStep r p slot unix mode) :=
  stepAtTotal_of_le (by simp only [RATE_BPS_PER_HOUR]; omega) hr

/-- The premises of `stepAtTotal_of_le` hold for the shipped rate and the reference price of a
    price of one unit. -/
theorem stepAtTotal_premise_witness : (200 : Nat) < 2 ^ 55 ∧ (2 ^ 32 : Nat) ≤ P_MAX_Q32 := by
  decide

set_option maxRecDepth 8192 in
/-- A step one slot and one second after the reference, toward a price twice the reference:
    `delta` is 9,544 and the reference moves to its upper bound `2^32 + 9,544`. -/
theorem stepAtTotal_witness :
    stepAtTotal 200 ⟨false, 2 ^ 32, 0, 0⟩ 2 1 1 .fresh = .ok ⟨false, 4294976840, 1, 1⟩ := by
  rfl

/-- Negative control: the same step does not jump to the price. -/
theorem stepAtTotal_witness_not_price :
    stepAtTotal 200 ⟨false, 2 ^ 32, 0, 0⟩ 2 1 1 .fresh ≠
      .ok ⟨false, 2 * 2 ^ 32, 1, 1⟩ := by
  rw [stepAtTotal_witness]
  simp

set_option maxRecDepth 8192 in
/-- A reference price of `2 * P_MAX_Q32` (above the premise): `lo` is above `hi = P_MAX_Q32` and
    the step stops in `clamp`. -/
theorem stepAtTotal_clamp_stop :
    stepAtTotal 200 ⟨false, 2 * P_MAX_Q32, 0, 0⟩ 1 1 1 .fresh = .error .clampBounds := by
  rfl

set_option maxRecDepth 8192 in
/-- A reference price of `2^127` (above the premise): `ref_q32 * num` leaves `u128`. -/
theorem stepAtTotal_overflow_stop :
    stepAtTotal 200 ⟨false, 2 ^ 127, 0, 0⟩ 1 1 1 .fresh = .error .integerOverflow := by
  rfl

/-- The premises of `breakerSidesTotal_of_lt` hold for a price of one unit and its reference. -/
theorem breakerSidesTotal_premise_witness :
    (1 : Nat) ≤ 2 ^ 64 - 1 ∧ (2 ^ 32 : Nat) < 2 ^ 114 := by
  decide

/-- A price equal to its reference is allowed. -/
theorem breakerTotal_witness : breakerTotal 1 (2 ^ 32) true = .ok true := by
  rfl

/-- Negative control: a price ten times its reference is refused. -/
theorem breakerTotal_witness_refused : breakerTotal 10 (2 ^ 32) true = .ok false := by
  rfl

/-- A reference price of `2^127` and a zero price (above the premise): `|pq - ref_q32| * 10_000`
    leaves `u128`. -/
theorem breakerTotal_overflow_stop : breakerTotal 0 (2 ^ 127) true = .error .integerOverflow := by
  rfl

end RealSpec.SecureStepTotal
