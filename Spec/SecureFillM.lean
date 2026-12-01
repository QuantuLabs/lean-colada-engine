/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FundingM

/-!
# Specification of the secure fill and its properties (module copy)

Module copy of the hand specification of the secure fill (`ColadaEngine/Spec/Secure.lean`,
`checkedFill` and `fill`) and of its properties (`ColadaEngine/Proofs/Secure.lean`, from
`fill_eq_checked` to `checkedFill_sell_in_range`), the same declarations word for word, in the
namespace `RealSpec.SecureFillM`, for the Lean `module` proofs. At d8a4d29f the two functions are
`secure::secure_fill` (secure.rs:74) and `secure::checked_secure_fill` (secure.rs:98); their
bodies are those the specification was written from (math.rs:582 and :612 at 5a45cbd).
Integers, no extracted code.

A hand-written model: `Interface.ConvertCallers` and `Interface.ConvertWide` state the equality of
the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.SecureFillM
open ColadaEngineM

/-- `SECURE_P_MAX_Q32` (secure.rs:14): the largest `u64` price in Q32. -/
def P_MAX_Q32 : Nat := (2 ^ 64 - 1) * 2 ^ 32

/-- `checked_secure_fill` (secure.rs:98; math.rs:612 at 5a45cbd): the fill price for a matcher price
    `x` quoted at oracle price `p`, rescaled to the reference: a buy pays at least the worse of the
    oracle and the reference (rounded up), a sell receives at most the worse of the two (rounded
    down, at least 1). -/
def checkedFill (x p refQ32 : Nat) (buy : Bool) : Except MathError Nat :=
  let pq := p * 2 ^ 32
  let s := if buy then max pq refQ32 else min pq refQ32
  let pd := max p 1
  if U256_MAX < s * x then .error .u256Overflow else
    let prod := s * x
    if buy then
      let q := ceilDiv prod pd
      let xq := if s < q then q else s
      let v := ceilDiv xq (2 ^ 32)
      if U64_MAX < v then .error .invalidNarrowing else .ok v
    else
      let q := prod / pd
      let xq := if q < s then q else s
      let v := xq / 2 ^ 32
      if U64_MAX < v then .error .invalidNarrowing else .ok (max v 1)

/-- `secure_fill` (secure.rs:74; math.rs:582 at 5a45cbd): `checked_secure_fill` with every failure
    saturated (a buy to `u64::MAX`, a sell to 1 on a product overflow, `u64::MAX` on a narrowing
    failure). -/
def fill (x p refQ32 : Nat) (buy : Bool) : Nat :=
  let pq := p * 2 ^ 32
  let s := if buy then max pq refQ32 else min pq refQ32
  let pd := max p 1
  if U256_MAX < s * x then (if buy then U64_MAX else 1) else
    let prod := s * x
    if buy then
      let q := ceilDiv prod pd
      let xq := if s < q then q else s
      let v := ceilDiv xq (2 ^ 32)
      if U64_MAX < v then U64_MAX else v
    else
      let q := prod / pd
      let xq := if q < s then q else s
      let v := xq / 2 ^ 32
      max (if U64_MAX < v then U64_MAX else v) 1

/-- `secure_fill` and `checked_secure_fill` agree whenever the checked one succeeds, for every
    value. -/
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

/-- Exact closed form of a checked buy (math.rs:612): the two roundings of the Rust (by `p`, then
    by `2^32`) give the value of a single upward rounding, and the refusals are exactly a 256-bit
    product overflow and a fill price above `u64::MAX`, on every input. -/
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
    of oracle and reference: the trader can never buy below either price. The bound `x ≤ v` needs
    `0 < p` (with `p = 0` the Rust divides by `max p 1`). -/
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

end RealSpec.SecureFillM
