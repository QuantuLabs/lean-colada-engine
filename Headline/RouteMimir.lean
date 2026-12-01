/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.RouteMimir

/-!
# Mimir price normalisation: headline theorems

Statements on `normalize_mimir_price_x64`, `normalize_mimir_price_x64_ceil` and `pow10_u128`
(`programs/engine/src/oracle/route.rs`, lines 33, 61 and 83, program commit 5b65de6c), first on
the specifications of `Spec/RouteMimirM.lean`, then on every model that satisfies
`Interface.RouteMimir.Refines`:

- the exponent check of route.rs:38-39: an exponent other than the expected one, or outside
  `[-18, 18]`, is refused with `InvalidOraclePrice` (code 8), whatever the price;
- an accepted mantissa `f` is the floor of the exact quotient `num / den` of the price at its
  decimal exponent: `f * den ≤ num < (f + 1) * den`;
- an accepted ceil `c` is the ceiling of the same quotient: `num ≤ c * den < num + den`;
- `pow10_u128 n` returns `10 ^ n` when `n ≤ 38`, and `Overflow` (code 2) from `n = 39` on.

Each statement with a hypothesis on its inputs has a witness on a concrete input, closed by
evaluation, and each statement on a specification a negative control. The file does not
establish that the specifications are the intended rule, nor anything about the callers of these
functions.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.RouteMimir
open RealSpec.RouteMimirM

/-- The numerator of the exact quotient that `normalize_mimir_price_x64` rounds down:
    `price * 10 ^ |e|` for a negative exponent, `price` otherwise. Not a Rust item. -/
def num (price : Nat) (e : Int) : Nat :=
  if e < 0 then price * 10 ^ e.natAbs else price

/-- The denominator of that quotient: `2 ^ 64` for a negative exponent, `2 ^ 64 * 10 ^ e`
    otherwise. Not a Rust item. -/
def den (e : Int) : Nat :=
  if e < 0 then 2 ^ 64 else 2 ^ 64 * 10 ^ e.natAbs

/-- The denominator `den e` is positive. -/
theorem den_pos (e : Int) : 0 < den e := by
  unfold den
  split
  · exact Nat.two_pow_pos 64
  · exact Nat.mul_pos (Nat.two_pow_pos 64) (Nat.pow_pos (by decide))

/-! ## The specifications -/

/-- An exponent other than the expected one, or outside `[-18, 18]`, is refused with
    `InvalidOraclePrice`, whatever the price. -/
theorem exponent_refused (price : Nat) (e expected : Int)
    (h : e ≠ expected ∨ e < -18 ∨ 18 < e) :
    normalizeMimir price e expected = .error INVALID_ORACLE_PRICE := by
  unfold normalizeMimir
  by_cases h1 : e ≠ expected
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_left (show e < -18 ∨ 18 < e by omega)]

/-- An accepted `mantissaCheck` returns its argument. -/
theorem mantissa_of_check {q f : Nat} (h : mantissaCheck q = .ok f) : f = q := by
  unfold mantissaCheck at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      rfl

/-- An accepted mantissa is the quotient `num / den`, rounded down. -/
theorem floor_eq (price : Nat) (e expected : Int) (f : Nat)
    (h : normalizeMimir price e expected = .ok f) : f = num price e / den e := by
  unfold normalizeMimir at h
  unfold num den
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hneg
          split at h
          · cases h
          · rw [ite_eq_left hneg, ite_eq_left hneg]
            exact mantissa_of_check h
        · rename_i hneg
          rw [ite_eq_right hneg, ite_eq_right hneg]
          split at h
          · exact mantissa_of_check h
          · have he : e.natAbs = 0 := Int.natAbs_eq_zero.mpr (by omega)
            rw [he, Nat.pow_zero, Nat.mul_one]
            exact mantissa_of_check h

/-- An accepted mantissa `f` is the floor of the exact quotient:
    `f * den e ≤ num price e < (f + 1) * den e`. -/
theorem floor_bounds (price : Nat) (e expected : Int) (f : Nat)
    (h : normalizeMimir price e expected = .ok f) :
    f * den e ≤ num price e ∧ num price e < (f + 1) * den e := by
  have hq := floor_eq price e expected f h
  have hd := den_pos e
  have h1 := Nat.div_add_mod (num price e) (den e)
  have h2 := Nat.mod_lt (num price e) hd
  rw [← hq] at h1
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

/-- The exactness test of the ceil is the divisibility of `num price e` by `den e`. -/
theorem exactDiv_eq (price : Nat) (e : Int) :
    exactDiv price e = decide (num price e % den e = 0) := by
  unfold exactDiv num den
  by_cases h : e < 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- An accepted ceil `c` is the ceiling of the exact quotient:
    `num price e ≤ c * den e < num price e + den e`. -/
theorem ceil_bounds (price : Nat) (e expected : Int) (c : Nat)
    (h : normalizeMimirCeil price e expected = .ok c) :
    num price e ≤ c * den e ∧ c * den e < num price e + den e := by
  unfold normalizeMimirCeil at h
  cases hf : normalizeMimir price e expected with
  | error x =>
    rw [hf] at h
    cases h
  | ok f =>
    rw [hf] at h
    change ((if exactDiv price e = true then .ok f
      else if 2 ^ 64 ≤ f + 1 then .error INVALID_ORACLE_PRICE else .ok (f + 1) :
        Except Nat Nat)) = .ok c at h
    have hd := den_pos e
    have h1 := Nat.div_add_mod (num price e) (den e)
    have h2 := Nat.mod_lt (num price e) hd
    rw [← floor_eq price e expected f hf] at h1
    rw [exactDiv_eq] at h
    split at h
    · rename_i hz
      have hz' : num price e % den e = 0 := of_decide_eq_true hz
      cases h
      rw [Nat.mul_comm]
      omega
    · rename_i hz
      have hz' : num price e % den e ≠ 0 := fun h0 => hz (decide_eq_true h0)
      split at h
      · cases h
      · cases h
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega

/-- `10 ^ n` is below `2 ^ 128` exactly when `n ≤ 38`. -/
theorem ten_pow_lt_iff (n : Nat) : 10 ^ n < 2 ^ 128 ↔ n ≤ 38 := by
  have h38 : 10 ^ 38 < 2 ^ 128 := by decide
  have h39 : 2 ^ 128 ≤ 10 ^ 39 := by decide
  constructor
  · intro h
    refine Nat.le_of_not_lt fun hn => ?_
    have h3 : 10 ^ 39 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  · intro h
    have h3 : 10 ^ n ≤ 10 ^ 38 := Nat.pow_le_pow_right (by decide) h
    omega

/-- `pow10 n` is `10 ^ n` for `n ≤ 38`. -/
theorem pow10_ok (n : Nat) (h : n ≤ 38) : pow10 n = .ok (10 ^ n) := by
  unfold pow10
  rw [ite_eq_right (Nat.not_le_of_lt ((ten_pow_lt_iff n).2 h))]

/-- `pow10 n` is refused with `Overflow` for `n ≥ 39`. -/
theorem pow10_overflow (n : Nat) (h : 39 ≤ n) : pow10 n = .error OVERFLOW := by
  unfold pow10
  have hn : ¬ n ≤ 38 := by omega
  rw [ite_eq_left (Nat.le_of_not_lt fun hl => hn ((ten_pow_lt_iff n).1 hl))]

/-! ## Witnesses and negative controls on the specifications -/

/-- `exponent_refused` on a concrete input: the exponent `19`, expected `19`, is refused. -/
theorem exponent_refused_witness :
    normalizeMimir (2 ^ 64) 19 19 = .error INVALID_ORACLE_PRICE := rfl

/-- The hypothesis of `exponent_refused` holds on a concrete input: `19` is outside
    `[-18, 18]`. -/
theorem exponent_refused_hyp_witness :
    (19 : Int) ≠ 19 ∨ (19 : Int) < -18 ∨ 18 < (19 : Int) := by
  decide

/-- Negative control of `exponent_refused`: the exponents `-18` and `18` themselves are accepted,
    so the refusal does not reach into `[-18, 18]`. -/
theorem exponent_negative_control :
    normalizeMimir (2 ^ 64) (-18) (-18) = .ok (10 ^ 18) ∧
      normalizeMimir (2 ^ 64 * 10 ^ 18) 18 18 = .ok 1 :=
  ⟨rfl, rfl⟩

/-- The price `5 * 2 ^ 64` at exponent `0` gives the mantissa `5`. -/
theorem floor_witness : normalizeMimir (5 * 2 ^ 64) 0 0 = .ok 5 := rfl

/-- The price `2 ^ 64` at exponent `-2` gives the mantissa `100`. -/
theorem floor_witness_neg : normalizeMimir (2 ^ 64) (-2) (-2) = .ok 100 := rfl

/-- Negative control of `floor_bounds`: the mantissa of `5 * 2 ^ 64` at exponent `0` is not
    `6`. -/
theorem floor_negative_control : normalizeMimir (5 * 2 ^ 64) 0 0 ≠ .ok 6 := by
  intro h
  rw [floor_witness] at h
  exact absurd (Except.ok.inj h) (by decide)

/-- The price `5 * 2 ^ 64 + 1` at exponent `0` gives the ceil `6`. -/
theorem ceil_witness : normalizeMimirCeil (5 * 2 ^ 64 + 1) 0 0 = .ok 6 := rfl

/-- Negative control of `ceil_bounds`: the ceil of `5 * 2 ^ 64 + 1` at exponent `0` is not the
    floor `5`. -/
theorem ceil_negative_control : normalizeMimirCeil (5 * 2 ^ 64 + 1) 0 0 ≠ .ok 5 := by
  intro h
  rw [ceil_witness] at h
  exact absurd (Except.ok.inj h) (by decide)

/-- `pow10_ok` at its bound: `pow10 38 = 10 ^ 38`. -/
theorem pow10_witness : pow10 38 = .ok (10 ^ 38) := pow10_ok 38 (Nat.le_refl 38)

/-- `pow10_overflow` at its bound: `pow10 39` is refused with `Overflow`. -/
theorem pow10_overflow_witness : pow10 39 = .error OVERFLOW := pow10_overflow 39 (Nat.le_refl 39)

/-- Negative control of `pow10_ok`: `pow10 39` is not `10 ^ 39`. -/
theorem pow10_negative_control : pow10 39 ≠ .ok (10 ^ 39) := by
  intro h
  rw [pow10_overflow_witness] at h
  cases h

/-! ## On every model that satisfies `Interface.RouteMimir.Refines` -/

variable {m : Interface.RouteMimir.Model}

/-- On the extracted function: an exponent other than the expected one, or outside
    `[-18, 18]`, is refused with `InvalidOraclePrice` (code 8), whatever the price. -/
theorem extracted_exponent_refused (h : Interface.RouteMimir.Refines m) (p : Std.U128)
    (x y : Std.I32) (hx : x.val ≠ y.val ∨ x.val < -18 ∨ 18 < x.val) :
    ∃ e, m.normalize_mimir_price_x64 p x y = ok (.Err e) ∧ m.code e = INVALID_ORACLE_PRICE :=
  (h.normalize_mimir_price_x64 p x y).spec_err (exponent_refused p.val x.val y.val hx)

/-- On the extracted function: an accepted mantissa is the floor of the exact quotient. -/
theorem extracted_floor_bounds (h : Interface.RouteMimir.Refines m) (p : Std.U128)
    (x y : Std.I32) (f : Std.U64) (hf : m.normalize_mimir_price_x64 p x y = ok (.Ok f)) :
    f.val * den x.val ≤ num p.val x.val ∧ num p.val x.val < (f.val + 1) * den x.val :=
  floor_bounds p.val x.val y.val f.val ((h.normalize_mimir_price_x64 p x y).ok_spec hf)

/-- On the extracted function: an accepted ceil is the ceiling of the exact quotient. -/
theorem extracted_ceil_bounds (h : Interface.RouteMimir.Refines m) (p : Std.U128)
    (x y : Std.I32) (c : Std.U64) (hc : m.normalize_mimir_price_x64_ceil p x y = ok (.Ok c)) :
    num p.val x.val ≤ c.val * den x.val ∧ c.val * den x.val < num p.val x.val + den x.val :=
  ceil_bounds p.val x.val y.val c.val ((h.normalize_mimir_price_x64_ceil p x y).ok_spec hc)

/-- On the extracted function: an accepted ceil is the accepted floor on the same inputs, or
    that floor plus one. -/
theorem extracted_ceil_floor (h : Interface.RouteMimir.Refines m) (p : Std.U128)
    (x y : Std.I32) (c : Std.U64) (hc : m.normalize_mimir_price_x64_ceil p x y = ok (.Ok c)) :
    ∃ f, m.normalize_mimir_price_x64 p x y = ok (.Ok f) ∧
      (c.val = f.val ∨ c.val = f.val + 1) := by
  obtain ⟨fv, hfv, hcf⟩ :=
    normalizeMimirCeil_ok _ _ _ _ ((h.normalize_mimir_price_x64_ceil p x y).ok_spec hc)
  obtain ⟨f, hf, rfl⟩ := (h.normalize_mimir_price_x64 p x y).spec_ok hfv
  exact ⟨f, hf, hcf⟩

/-- On the extracted function: `pow10_u128 n` returns `10 ^ n` for `n ≤ 38`. -/
theorem extracted_pow10_ok (h : Interface.RouteMimir.Refines m) (n : Std.U32) (hn : n.val ≤ 38) :
    ∃ v, m.pow10_u128 n = ok (.Ok v) ∧ v.val = 10 ^ n.val :=
  (h.pow10_u128 n).spec_ok (pow10_ok n.val hn)

/-- On the extracted function: `pow10_u128 n` is refused with `Overflow` (code 2) for
    `n ≥ 39`. -/
theorem extracted_pow10_overflow (h : Interface.RouteMimir.Refines m) (n : Std.U32)
    (hn : 39 ≤ n.val) :
    ∃ e, m.pow10_u128 n = ok (.Err e) ∧ m.code e = OVERFLOW :=
  (h.pow10_u128 n).spec_err (pow10_overflow n.val hn)

/-! ## Witnesses on every model that satisfies `Refines` -/

/-- The hypotheses of `extracted_floor_bounds` and `extracted_ceil_floor` hold on a concrete
    input: the price `5 * 2 ^ 64` at exponent `0` is accepted with the mantissa `5`. -/
theorem extracted_floor_witness (h : Interface.RouteMimir.Refines m) :
    ∃ f, m.normalize_mimir_price_x64 92233720368547758080#u128 0#i32 0#i32 = ok (.Ok f) ∧
      f.val = 5 := by
  have hp : (92233720368547758080#u128 : Std.U128).val = 5 * 2 ^ 64 := by decide
  have hz : (0#i32 : Std.I32).val = 0 := by decide
  have hs := h.normalize_mimir_price_x64 92233720368547758080#u128 0#i32 0#i32
  rw [hp, hz, floor_witness] at hs
  exact hs.spec_ok rfl

/-- The hypotheses of `extracted_ceil_bounds` hold on a concrete input: the price
    `5 * 2 ^ 64 + 1` at exponent `0` gives the ceil `6`. -/
theorem extracted_ceil_witness (h : Interface.RouteMimir.Refines m) :
    ∃ c, m.normalize_mimir_price_x64_ceil 92233720368547758081#u128 0#i32 0#i32 =
      ok (.Ok c) ∧ c.val = 6 := by
  have hp : (92233720368547758081#u128 : Std.U128).val = 5 * 2 ^ 64 + 1 := by decide
  have hz : (0#i32 : Std.I32).val = 0 := by decide
  have hs := h.normalize_mimir_price_x64_ceil 92233720368547758081#u128 0#i32 0#i32
  rw [hp, hz, ceil_witness] at hs
  exact hs.spec_ok rfl

/-- The hypothesis of `extracted_exponent_refused` holds on a concrete input: the exponent `19`,
    expected `19`, is outside `[-18, 18]`. -/
theorem extracted_exponent_witness : (19#i32 : Std.I32).val ≠ (19#i32 : Std.I32).val ∨
    (19#i32 : Std.I32).val < -18 ∨ 18 < (19#i32 : Std.I32).val := by
  decide

/-- The hypotheses of `extracted_pow10_ok` and `extracted_pow10_overflow` hold on concrete
    inputs: `38` and `39`. -/
theorem extracted_pow10_witness :
    (38#u32 : Std.U32).val ≤ 38 ∧ 39 ≤ (39#u32 : Std.U32).val := by
  decide

end Headline.RouteMimir
