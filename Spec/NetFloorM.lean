/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.NetM

/-!
# Hand specification of `accounting::solvency::net_exposure_above_floor_allowed`

Hand specification of `accounting::solvency::net_exposure_above_floor_allowed` (solvency.rs:839
at the program candidate d8a4d29f), of its helper `point_value_cmp` (:822) and of the constants
`NET_FLOOR_DEFAULT_BPS`, `NET_CAP_BPS` and `NET_SIDE_GAIN_BPS` (:769-773): above the market's
floor, a trade may land when its side's lead after the trade stays
within the cap of the backing and the trade's own side, before the trade, is not in profit at the
point beyond the gain. On integers; nothing here is extracted.

A hand-written model: `Interface.NetFloor` and `Interface.PointValueCmp` state the equality of the
extracted functions with it.
-/

@[expose] public section

namespace RealSpec.NetFloorM
open RealSpec.NetM (within lead)

/-- `NET_FLOOR_DEFAULT_BPS`: the floor, in bps of the backing, that a market's field 0 reads as. -/
def floorDefault : Nat := 500

/-- `NET_CAP_BPS`: the largest lead, in bps of the backing, that a side may take above the floor. -/
def cap : Nat := 3000

/-- `NET_SIDE_GAIN_BPS`: the average profit, in bps of a side's entry notional, beyond which the
    side is held at the floor. -/
def gain : Nat := 300

/-- The compile-time assertion of solvency.rs:774: floor default < cap < 10,000, and gain < 10,000.
    -/
theorem constants_ordered : floorDefault < cap ∧ cap < 10000 ∧ gain < 10000 :=
  ⟨by decide, by decide, by decide⟩

/-- `point_value_cmp base point quote bps`: `base · point · 10000` against `quote · bps · 2^64`. -/
def pointValueCmp (base point quote bps : Nat) : Ordering :=
  compare (base * point * 10000) (quote * bps * 2 ^ 64)

/-- The gain key: the trade's own side, before the trade, is held at the floor. `g0` and `n0` are
    the gross base and the gross entry notional before the trade; `side0` is the long base and the
    short entry notional of the side aggregates before the trade (`none` without side aggregates).
    A buy is held when the longs have an entry notional `n0 - shortEntry` that is not 0 and their
    base is worth more at the point than that notional moved up by the gain:
    `(n0 - shortEntry) · (10000 + gain) · 2^64 < long · point · 10000`. A sell is held when the
    shorts have an entry notional that is not 0 and their base `g0 - long` is worth less at the
    point than that notional moved down by the gain:
    `(g0 - long) · point · 10000 < shortEntry · (10000 - gain) · 2^64`. Each subtraction stops at
    0. Without side aggregates before the trade, nothing is held. -/
def held (g0 n0 : Nat) : Option (Nat × Nat) → Bool → Nat → Bool
  | none, _, _ => false
  | some (long, shortEntry), true, point =>
    decide (n0 - shortEntry ≠ 0 ∧
      (n0 - shortEntry) * (10000 + gain) * 2 ^ 64 < long * point * 10000)
  | some (long, shortEntry), false, point =>
    decide (shortEntry ≠ 0 ∧
      (g0 - long) * point * 10000 < shortEntry * (10000 - gain) * 2 ^ 64)

/-- `net_exposure_above_floor_allowed`: the trade's side after the trade is within the cap of the
    backing (`within` at `cap`, on the candidate's side aggregates `side` and gross base `gross`),
    and the trade's own side before the trade is not held. -/
def allowed (side : Option Nat) (gross : Nat) (g0 n0 : Nat) (side0 : Option (Nat × Nat))
    (buy : Bool) (point backing : Nat) : Bool :=
  within side gross buy point backing cap && !held g0 n0 side0 buy point

/-- Without side aggregates before the trade, nothing is held. -/
theorem held_none (g0 n0 : Nat) (buy : Bool) (point : Nat) : held g0 n0 none buy point = false :=
  rfl

/-- A buy is held exactly when the longs' entry notional is not 0 and
    `(n0 - shortEntry) · 10300 · 2^64 < long · point · 10000`. -/
theorem held_buy_iff {g0 n0 long shortEntry point : Nat} :
    held g0 n0 (some (long, shortEntry)) true point = true ↔
      n0 - shortEntry ≠ 0 ∧ (n0 - shortEntry) * 10300 * 2 ^ 64 < long * point * 10000 := by
  rw [held, decide_eq_true_eq]; rfl

/-- A sell is held exactly when the shorts' entry notional is not 0 and
    `(g0 - long) · point · 10000 < shortEntry · 9700 · 2^64`. -/
theorem held_sell_iff {g0 n0 long shortEntry point : Nat} :
    held g0 n0 (some (long, shortEntry)) false point = true ↔
      shortEntry ≠ 0 ∧ (g0 - long) * point * 10000 < shortEntry * 9700 * 2 ^ 64 := by
  rw [held, decide_eq_true_eq]; rfl

/-- A side without entries is not held: a buy when `n0 - shortEntry = 0`, a sell when
    `shortEntry = 0`. -/
theorem not_held_no_entry {g0 n0 long shortEntry point : Nat} {buy : Bool}
    (h : (buy = true ∧ n0 - shortEntry = 0) ∨ (buy = false ∧ shortEntry = 0)) :
    held g0 n0 (some (long, shortEntry)) buy point = false := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [held, h]; exact decide_eq_false (fun hh => hh.1 rfl)
  · rw [held, h]; exact decide_eq_false (fun hh => hh.1 rfl)

/-- Equality passes: a buy whose longs are worth exactly their entry notional moved up by the gain,
    and a sell whose shorts are worth exactly their entry notional moved down by the gain, are not
    held. -/
theorem not_held_at_equality {g0 n0 long shortEntry point : Nat} {buy : Bool}
    (h : (buy = true ∧ long * point * 10000 = (n0 - shortEntry) * 10300 * 2 ^ 64) ∨
      (buy = false ∧ (g0 - long) * point * 10000 = shortEntry * 9700 * 2 ^ 64)) :
    held g0 n0 (some (long, shortEntry)) buy point = false := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [Bool.eq_false_iff]; intro hh; rw [held_buy_iff, h] at hh; exact Nat.lt_irrefl _ hh.2
  · rw [Bool.eq_false_iff]; intro hh; rw [held_sell_iff, h] at hh; exact Nat.lt_irrefl _ hh.2

/-- The buy key read through `point_value_cmp`: when the longs' entry notional `n0 - shortEntry` is
    not 0, the buy is held exactly when `point_value_cmp long point (n0 - shortEntry) 10300` is
    `Greater`. -/
theorem held_buy_cmp {g0 n0 long shortEntry point : Nat} (he : n0 - shortEntry ≠ 0) :
    held g0 n0 (some (long, shortEntry)) true point =
      decide (pointValueCmp long point (n0 - shortEntry) 10300 = Ordering.gt) := by
  rw [Bool.eq_iff_iff, held_buy_iff, decide_eq_true_eq, pointValueCmp, Nat.compare_eq_gt]
  exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩

/-- The sell key read through `point_value_cmp`: when the shorts' entry notional is not 0, the sell
    is held exactly when `point_value_cmp (g0 - long) point shortEntry 9700` is `Less`. -/
theorem held_sell_cmp {g0 n0 long shortEntry point : Nat} (he : shortEntry ≠ 0) :
    held g0 n0 (some (long, shortEntry)) false point =
      decide (pointValueCmp (g0 - long) point shortEntry 9700 = Ordering.lt) := by
  rw [Bool.eq_iff_iff, held_sell_iff, decide_eq_true_eq, pointValueCmp, Nat.compare_eq_lt]
  exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩

/-- Without side aggregates before the trade, the trade is allowed exactly when it is within the
    cap. -/
theorem allowed_none_before (side : Option Nat) (gross g0 n0 : Nat) (buy : Bool)
    (point backing : Nat) :
    allowed side gross g0 n0 none buy point backing = within side gross buy point backing cap := by
  show (within side gross buy point backing cap && !held g0 n0 none buy point) = _
  rw [held_none, Bool.not_false, Bool.and_true]

/-- An allowed trade on a candidate with side aggregates has its lead within the cap:
    `lead · point · 10000 ≤ backing · 3000 · 2^64`. -/
theorem allowed_lead_le_cap {long gross g0 n0 point backing : Nat} {side0 : Option (Nat × Nat)}
    {buy : Bool} (h : allowed (some long) gross g0 n0 side0 buy point backing = true) :
    lead buy long gross * point * 10000 ≤ backing * 3000 * 2 ^ 64 := by
  have h' : (within (some long) gross buy point backing cap &&
      !held g0 n0 side0 buy point) = true :=
    h
  rw [Bool.and_eq_true] at h'
  have h1 : decide (lead buy long gross * point * 10000 ≤ backing * cap * 2 ^ 64) = true := h'.1
  exact of_decide_eq_true h1

/-- With side aggregates on the candidate, a trade is allowed exactly when its lead fits the cap
    and its own side before the trade is not held. -/
theorem allowed_iff {long gross g0 n0 point backing : Nat} {side0 : Option (Nat × Nat)}
    {buy : Bool} :
    allowed (some long) gross g0 n0 side0 buy point backing = true ↔
      lead buy long gross * point * 10000 ≤ backing * 3000 * 2 ^ 64 ∧
        held g0 n0 side0 buy point = false := by
  show (within (some long) gross buy point backing cap && !held g0 n0 side0 buy point) = true ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true']
  show decide (lead buy long gross * point * 10000 ≤ backing * cap * 2 ^ 64) = true ∧ _ ↔ _
  rw [decide_eq_true_eq]; rfl

/-- The six 128-bit values of `point_value_cmp` (solvency.rs:823-828), on integers: `low` and
    `high` are the low 64 bits and the rest of `base · point`, `w0`, `w1` and `w2` the limbs of
    that product times 10,000, and `r` is `quote · bps`. -/
structure Steps where
  low : Nat
  high : Nat
  w0 : Nat
  w1 : Nat
  w2 : Nat
  r : Nat

/-- The values of `point_value_cmp`'s six steps, read from the Rust as integer operations: `low =
    (base mod 2^64) · point`, `high = ⌊base / 2^64⌋ · point + ⌊low / 2^64⌋`, `w0 = (low mod 2^64) ·
    10000`, `w1 = (high mod 2^64) · 10000 + ⌊w0 / 2^64⌋`, `w2 = ⌊high / 2^64⌋ · 10000 +
    ⌊w1 / 2^64⌋`, `r = quote · bps`. -/
def steps (base point quote bps : Nat) : Steps :=
  let low := base % 2 ^ 64 * point
  let high := base / 2 ^ 64 * point + low / 2 ^ 64
  let w0 := low % 2 ^ 64 * 10000
  let w1 := high % 2 ^ 64 * 10000 + w0 / 2 ^ 64
  let w2 := high / 2 ^ 64 * 10000 + w1 / 2 ^ 64
  ⟨low, high, w0, w1, w2, quote * bps⟩

/-- No step of `point_value_cmp` wraps: for every 128-bit base and 64-bit point, quote and bps, the
    six values stay below `2^128` (`low ≤ (2^64 - 1)^2`, `high < 2^128`, `w0 < 2^78`,
    `w1 < 2^78 + 2^14`, `w2 < 2^78 + 2^15`, `r ≤ (2^64 - 1)^2`), so each wrapping operation of the
    Rust is the integer operation. -/
theorem steps_lt {base point quote bps : Nat} (hb : base < 2 ^ 128) (hp : point < 2 ^ 64)
    (hq : quote < 2 ^ 64) (hs : bps < 2 ^ 64) :
    (steps base point quote bps).low ≤ (2 ^ 64 - 1) ^ 2 ∧
      (steps base point quote bps).high < 2 ^ 128 ∧
      (steps base point quote bps).w0 < 2 ^ 78 ∧
      (steps base point quote bps).w1 < 2 ^ 78 + 2 ^ 14 ∧
      (steps base point quote bps).w2 < 2 ^ 78 + 2 ^ 15 ∧
      (steps base point quote bps).r ≤ (2 ^ 64 - 1) ^ 2 := by
  simp only [steps, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at *
  have hlo : base % 18446744073709551616 ≤ 18446744073709551615 := by omega
  have hhi : base / 18446744073709551616 ≤ 18446744073709551615 := by omega
  have hp' : point ≤ 18446744073709551615 := by omega
  have h1 : base % 18446744073709551616 * point ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul hlo hp'
  have h2 : base / 18446744073709551616 * point ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul hhi hp'
  have h3 : quote * bps ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (show quote ≤ 18446744073709551615 by omega)
      (show bps ≤ 18446744073709551615 by omega)
  generalize base % 18446744073709551616 * point = low at h1 ⊢
  generalize base / 18446744073709551616 * point = x at h2 ⊢
  generalize quote * bps = r at h3 ⊢
  omega

/-- The limbs of `point_value_cmp`, high to low, are those of the two 256-bit numbers it compares:
    `base · point · 10000` has the limbs `⌊w2 / 2^64⌋`, `w2 mod 2^64`, `w1 mod 2^64`,
    `w0 mod 2^64`, and `quote · bps · 2^64` the limbs `0`, `⌊r / 2^64⌋`, `r mod 2^64`, `0`. -/
theorem steps_value (base point quote bps : Nat) :
    base * point * 10000 =
        (steps base point quote bps).w2 / 2 ^ 64 * 2 ^ 192 +
          (steps base point quote bps).w2 % 2 ^ 64 * 2 ^ 128 +
          (steps base point quote bps).w1 % 2 ^ 64 * 2 ^ 64 +
          (steps base point quote bps).w0 % 2 ^ 64 ∧
      quote * bps * 2 ^ 64 =
        (steps base point quote bps).r / 2 ^ 64 * 2 ^ 128 +
          (steps base point quote bps).r % 2 ^ 64 * 2 ^ 64 := by
  have e : base * point = base / 2 ^ 64 * point * 2 ^ 64 + base % 2 ^ 64 * point := by
    have h := Nat.div_add_mod base (2 ^ 64)
    calc base * point = (2 ^ 64 * (base / 2 ^ 64) + base % 2 ^ 64) * point := by rw [h]
      _ = base / 2 ^ 64 * point * 2 ^ 64 + base % 2 ^ 64 * point := by
        rw [Nat.add_mul, Nat.mul_comm (2 ^ 64) (base / 2 ^ 64), Nat.mul_right_comm]
  simp only [steps, Nat.reducePow] at *
  rw [e]
  generalize base / 18446744073709551616 * point = x
  generalize base % 18446744073709551616 * point = low
  generalize quote * bps = r
  omega

end RealSpec.NetFloorM
