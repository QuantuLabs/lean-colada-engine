/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.U256Ops
public import Headline.U256

/-!
# Headline theorems on the extracted `num::u256` operations and `num::q64` products

Headline theorems on the extracted `num::u256` operations and `num::q64` products, from
`Interface.U256Ops`: a value they return is the exact result, never a wrapped one, and an error
they return names the bound that was passed.

The theorems take the `Refines` statements of `Interface.U256Ops` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.U256Ops
open Interface.U256Ops
open Interface.U256 (value)

variable {m : Model}

theorem ok_inj {α : Type} {x : Result α} {r v : α} (hr : x = ok r) (hv : x = ok v) : r = v :=
  Result.ok_injective (hr.symm.trans hv)

/-- From `r`, a value satisfying `Q` when `P` holds and an error satisfying `R` when it does not:
    a returned value comes with `P` and `Q`, a returned error with `¬ P` and `R`. -/
theorem read {α E : Type} {x : Result (core.result.Result α E)} {r : core.result.Result α E}
    {P : Prop} {Q : α → Prop} {R : E → Prop} (hr : x = ok r)
    (hok : P → ∃ c, r = .Ok c ∧ Q c) (herr : ¬ P → ∃ e, r = .Err e ∧ R e) :
    (∀ c, x = ok (.Ok c) → P ∧ Q c) ∧ (∀ e, x = ok (.Err e) → ¬ P ∧ R e) := by
  refine ⟨fun c hc => ?_, fun e he => ?_⟩
  · have e1 := ok_inj hr hc
    by_cases hp : P
    · obtain ⟨c', e2, hq⟩ := hok hp
      rw [e1] at e2
      cases e2
      exact ⟨hp, hq⟩
    · obtain ⟨e', e2, -⟩ := herr hp
      rw [e1] at e2
      cases e2
  · have e1 := ok_inj hr he
    by_cases hp : P
    · obtain ⟨c', e2, -⟩ := hok hp
      rw [e1] at e2
      cases e2
    · obtain ⟨e', e2, hq⟩ := herr hp
      rw [e1] at e2
      cases e2
      exact ⟨hp, hq⟩

/-- `checked_add` returns a value only when the sum of the values is below `2^256`, and it is
    that sum; it returns `U256Overflow` only when the sum is `2^256` or more. -/
theorem checked_add_exact (h : Refines m) (a b : Array Std.U64 4#usize) :
    (∀ c, m.checked_add a b = ok (.Ok c) →
      value a + value b < 2 ^ 256 ∧ value c = value a + value b) ∧
    (∀ e, m.checked_add a b = ok (.Err e) →
      ¬ value a + value b < 2 ^ 256 ∧ m.math e = .U256Overflow) := by
  obtain ⟨r, hr, hok, herr⟩ := h.checked_add a b
  exact read hr hok (fun _ => herr (by omega))

/-- `checked_sub` returns a value only when the first value is at least the second, and it is the
    difference; it returns `U256Underflow` only when the first value is below the second. -/
theorem checked_sub_exact (h : Refines m) (a b : Array Std.U64 4#usize) :
    (∀ c, m.checked_sub a b = ok (.Ok c) →
      value b ≤ value a ∧ value c = value a - value b) ∧
    (∀ e, m.checked_sub a b = ok (.Err e) →
      ¬ value b ≤ value a ∧ m.math e = .U256Underflow) := by
  obtain ⟨r, hr, hok, herr⟩ := h.checked_sub a b
  exact read hr hok (fun _ => herr (by omega))

/-- `checked_mul_u64` returns a value only when the product is below `2^256`, and it is that
    product; it returns `U256Overflow` only when the product is `2^256` or more. -/
theorem checked_mul_u64_exact (h : Refines m) (a : Array Std.U64 4#usize) (v : Std.U64) :
    (∀ c, m.checked_mul_u64 a v = ok (.Ok c) →
      value a * v.val < 2 ^ 256 ∧ value c = value a * v.val) ∧
    (∀ e, m.checked_mul_u64 a v = ok (.Err e) →
      ¬ value a * v.val < 2 ^ 256 ∧ m.math e = .U256Overflow) := by
  obtain ⟨r, hr, hok, herr⟩ := h.checked_mul_u64 a v
  exact read hr hok (fun _ => herr (by omega))

/-- `checked_mul_u128` returns a value only when the product is below `2^256`, and it is that
    product; it returns `U256Overflow` only when the product is `2^256` or more. -/
theorem checked_mul_u128_exact (h : Refines m) (a : Array Std.U64 4#usize) (v : Std.U128) :
    (∀ c, m.checked_mul_u128 a v = ok (.Ok c) →
      value a * v.val < 2 ^ 256 ∧ value c = value a * v.val) ∧
    (∀ e, m.checked_mul_u128 a v = ok (.Err e) →
      ¬ value a * v.val < 2 ^ 256 ∧ m.math e = .U256Overflow) := by
  obtain ⟨r, hr, hok, herr⟩ := h.checked_mul_u128 a v
  exact read hr hok (fun _ => herr (by omega))

/-- `div_rem_bounded` returns a quotient and a remainder only when the denominator is not zero:
    the value is the quotient times the denominator plus the remainder, and the remainder is
    below the denominator. It returns `ZeroDenominator` only for a zero denominator. -/
theorem div_rem_bounded_exact (h : Refines m) (a d : Array Std.U64 4#usize) :
    (∀ q s, m.div_rem_bounded a d = ok (.Ok (q, s)) →
      value d ≠ 0 ∧ value a = value q * value d + value s ∧ value s < value d) ∧
    (∀ e, m.div_rem_bounded a d = ok (.Err e) →
      value d = 0 ∧ m.math e = .ZeroDenominator) := by
  obtain ⟨r, hr, hz, hnz⟩ := h.div_rem_bounded a d
  have k := read (P := value d ≠ 0)
    (Q := fun p => value p.1 = value a / value d ∧ value p.2 = value a % value d)
    (R := fun e => m.math e = .ZeroDenominator) hr
    (fun hp => by
      obtain ⟨q, s, e, hq, hs⟩ := hnz hp
      exact ⟨(q, s), e, hq, hs⟩)
    (fun hp => hz (by omega))
  refine ⟨fun q s hqs => ?_, fun e he => ?_⟩
  · obtain ⟨hd, hq, hs⟩ := k.1 (q, s) hqs
    have hq' : value q = value a / value d := hq
    have hs' : value s = value a % value d := hs
    refine ⟨hd, ?_, ?_⟩
    · rw [hq', hs', Nat.div_add_mod']
    · rw [hs']
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero hd)
  · obtain ⟨hd, he'⟩ := k.2 e he
    exact ⟨by omega, he'⟩

/-- `div_ceil_bounded` returns a quotient only when the denominator is not zero, and it is the
    quotient rounded up: its product with the denominator reaches the value by less than the
    denominator. It returns `ZeroDenominator` only for a zero denominator. -/
theorem div_ceil_bounded_exact (h : Refines m) (a d : Array Std.U64 4#usize) :
    (∀ c, m.div_ceil_bounded a d = ok (.Ok c) →
      value d ≠ 0 ∧ value a ≤ value c * value d ∧ value c * value d < value a + value d) ∧
    (∀ e, m.div_ceil_bounded a d = ok (.Err e) →
      value d = 0 ∧ m.math e = .ZeroDenominator) := by
  obtain ⟨r, hr, hz, hnz⟩ := h.div_ceil_bounded a d
  have k := read (R := fun e => m.math e = .ZeroDenominator) hr hnz (fun hp => hz (by omega))
  refine ⟨fun c hc => ?_, fun e he => ?_⟩
  · obtain ⟨hd, hv⟩ := k.1 c hc
    have h1 := Nat.div_add_mod (value a + value d - 1) (value d)
    have h2 := Nat.mod_lt (value a + value d - 1) (Nat.pos_of_ne_zero hd)
    rw [← hv, Nat.mul_comm] at h1
    generalize (value a + value d - 1) % value d = t at h1 h2
    exact ⟨hd, by omega, by omega⟩
  · obtain ⟨hd, he'⟩ := k.2 e he
    exact ⟨by omega, he'⟩

/-- `mul_q64_floor` returns a value only when neither factor is zero, and it is the product
    divided by `2^64`, rounded down. -/
theorem mul_q64_floor_exact (h : Refines m) (x y : Std.U128) (z : Std.U128)
    (hz : m.mul_q64_floor x y = ok (.Ok z)) :
    x.val ≠ 0 ∧ y.val ≠ 0 ∧ z.val = x.val * y.val / 2 ^ 64 := by
  obtain ⟨r, hr, h0, hok, herr⟩ := h.mul_q64_floor x y
  have e1 := ok_inj hr hz
  by_cases hx : x.val = 0 ∨ y.val = 0
  · obtain ⟨e, e2, -⟩ := h0 hx
    rw [e1] at e2
    cases e2
  · have hx0 : x.val ≠ 0 := fun h' => hx (Or.inl h')
    have hy0 : y.val ≠ 0 := fun h' => hx (Or.inr h')
    by_cases hb : x.val * y.val / 2 ^ 64 < 2 ^ 128
    · obtain ⟨z', e2, hz'⟩ := hok hx0 hy0 hb
      rw [e1] at e2
      cases e2
      exact ⟨hx0, hy0, hz'⟩
    · obtain ⟨e, e2, -⟩ := herr hx0 hy0 (by omega)
      rw [e1] at e2
      cases e2

/-- `mul_q64_ceil` returns a value only when neither factor is zero, and it is the product divided
    by `2^64`, rounded up. -/
theorem mul_q64_ceil_exact (h : Refines m) (x y : Std.U128) (z : Std.U128)
    (hz : m.mul_q64_ceil x y = ok (.Ok z)) :
    x.val ≠ 0 ∧ y.val ≠ 0 ∧ z.val = (x.val * y.val + 2 ^ 64 - 1) / 2 ^ 64 := by
  obtain ⟨r, hr, h0, hok, herr⟩ := h.mul_q64_ceil x y
  have e1 := ok_inj hr hz
  by_cases hx : x.val = 0 ∨ y.val = 0
  · obtain ⟨e, e2, -⟩ := h0 hx
    rw [e1] at e2
    cases e2
  · have hx0 : x.val ≠ 0 := fun h' => hx (Or.inl h')
    have hy0 : y.val ≠ 0 := fun h' => hx (Or.inr h')
    by_cases hb : (x.val * y.val + 2 ^ 64 - 1) / 2 ^ 64 < 2 ^ 128
    · obtain ⟨z', e2, hz'⟩ := hok hx0 hy0 hb
      rw [e1] at e2
      cases e2
      exact ⟨hx0, hy0, hz'⟩
    · obtain ⟨e, e2, -⟩ := herr hx0 hy0 (by omega)
      rw [e1] at e2
      cases e2

/-- When both products return a value, the one rounded up is the one rounded down, plus one
    exactly when the product is not a multiple of `2^64`. -/
theorem mul_q64_floor_ceil (h : Refines m) (x y : Std.U128) {f c : Std.U128}
    (hf : m.mul_q64_floor x y = ok (.Ok f)) (hc : m.mul_q64_ceil x y = ok (.Ok c)) :
    (x.val * y.val % 2 ^ 64 = 0 → c.val = f.val) ∧
    (x.val * y.val % 2 ^ 64 ≠ 0 → c.val = f.val + 1) := by
  obtain ⟨-, -, vf⟩ := mul_q64_floor_exact h x y f hf
  obtain ⟨-, -, vc⟩ := mul_q64_ceil_exact h x y c hc
  rw [vf, vc]
  generalize x.val * y.val = P
  exact ⟨fun h0 => by omega, fun h0 => by omega⟩

end Headline.U256Ops
