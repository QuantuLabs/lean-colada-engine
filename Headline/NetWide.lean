/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.NetWide

/-!
# Headline theorems on the extracted `wide`

Headline theorems on the extracted `wide` (solvency.rs:791, nested in
`net_exposure_within_limit`), from `Interface.NetWide` and `Spec/NetWideM.lean`: it never fails,
its two limbs are the product, the high limb is 0 exactly when the product fits 64 bits, it does
not depend on the order of its arguments, and comparing two results limb by limb compares the
products.

The theorems take the `Refines` statements of `Interface.NetWide` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.NetWide
open Interface.NetWide

variable {m : Model}

/-- What the specification's limbs are, as numbers. -/
theorem spec_limbs {a b hi lo : Nat} (h : (hi, lo) = Spec.NetWideM.wide a b) :
    hi = a * b / 2 ^ 64 ∧ lo = a * b % 2 ^ 64 := by
  simp only [Spec.NetWideM.wide, Prod.mk.injEq] at h
  exact h

/-- `wide` answers on every input: it does not panic and does not fail an arithmetic check. -/
theorem total (h : Refines m) (a b : Std.U64) : ∃ hi lo, m.wide a b = ok (hi, lo) :=
  let ⟨hi, lo, hw, _⟩ := h.wide a b
  ⟨hi, lo, hw⟩

/-- The high limb times `2^64` plus the low limb is the product. -/
theorem product (h : Refines m) {a b hi lo : Std.U64} (hw : m.wide a b = ok (hi, lo)) :
    hi.val * 2 ^ 64 + lo.val = a.val * b.val := by
  obtain ⟨hi', lo', hw', hs⟩ := h.wide a b
  rw [hw] at hw'
  have e := Result.ok_injective hw'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨h1, h2⟩ := spec_limbs hs
  rw [h1, h2]
  exact Nat.div_add_mod' (a.val * b.val) (2 ^ 64)

/-- The low limb is the product modulo `2^64` (the wrapping product) and the high limb the product
    divided by `2^64`. -/
theorem limbs (h : Refines m) {a b hi lo : Std.U64} (hw : m.wide a b = ok (hi, lo)) :
    hi.val = a.val * b.val / 2 ^ 64 ∧ lo.val = a.val * b.val % 2 ^ 64 := by
  obtain ⟨hi', lo', hw', hs⟩ := h.wide a b
  rw [hw] at hw'
  have e := Result.ok_injective hw'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact spec_limbs hs

/-- The high limb is 0 exactly when the product is below `2^64`. -/
theorem high_zero_iff (h : Refines m) {a b hi lo : Std.U64} (hw : m.wide a b = ok (hi, lo)) :
    hi.val = 0 ↔ a.val * b.val < 2 ^ 64 := by
  obtain ⟨h1, _⟩ := limbs h hw
  rw [h1]
  generalize a.val * b.val = n
  omega

/-- The high limb is at most `2^64 - 2`: the product of two 64-bit numbers is at most
    `(2^64 - 1)^2`. -/
theorem high_le (h : Refines m) {a b hi lo : Std.U64} (hw : m.wide a b = ok (hi, lo)) :
    hi.val ≤ 2 ^ 64 - 2 := by
  obtain ⟨h1, _⟩ := limbs h hw
  have ha : a.val ≤ 2 ^ 64 - 1 := by
    have := a.hBounds
    simp only [UScalarTy.numBits] at this
    omega
  have hb : b.val ≤ 2 ^ 64 - 1 := by
    have := b.hBounds
    simp only [UScalarTy.numBits] at this
    omega
  have hab : a.val * b.val ≤ 340282366920938463426481119284349108225 :=
    Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)
  rw [h1]
  generalize a.val * b.val = n at hab ⊢
  omega

/-- `wide` does not depend on the order of its arguments. -/
theorem comm (h : Refines m) (a b : Std.U64) {p q : Std.U64 × Std.U64}
    (hp : m.wide a b = ok p) (hq : m.wide b a = ok q) : p = q := by
  obtain ⟨h1, h2⟩ := limbs h (show m.wide a b = ok (p.1, p.2) from hp)
  obtain ⟨h3, h4⟩ := limbs h (show m.wide b a = ok (q.1, q.2) from hq)
  rw [Nat.mul_comm b.val a.val] at h3 h4
  exact Prod.ext (UScalar.eq_of_val_eq (h1.trans h3.symm)) (UScalar.eq_of_val_eq (h2.trans h4.symm))

/-- A product by 0 has both limbs 0. -/
theorem by_zero (h : Refines m) {a b hi lo : Std.U64} (hw : m.wide a b = ok (hi, lo))
    (hb : b.val = 0) : hi.val = 0 ∧ lo.val = 0 := by
  obtain ⟨h1, h2⟩ := limbs h hw
  rw [hb, Nat.mul_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- A product by 1 has high limb 0 and low limb the other factor. -/
theorem by_one (h : Refines m) {a b hi lo : Std.U64} (hw : m.wide a b = ok (hi, lo))
    (hb : b.val = 1) : hi.val = 0 ∧ lo.val = a.val := by
  obtain ⟨h1, h2⟩ := limbs h hw
  have ha := a.hBounds
  simp only [UScalarTy.numBits] at ha
  rw [hb, Nat.mul_one] at h1 h2
  omega

/-- Two results compared limb by limb (high limbs first) compare the products: the order
    `net_exposure_within_limit` reads its limbs in. -/
theorem lex_le_iff (h : Refines m) {a b c d hi lo hi' lo' : Std.U64}
    (hw : m.wide a b = ok (hi, lo)) (hw' : m.wide c d = ok (hi', lo')) :
    (hi.val < hi'.val ∨ (hi.val = hi'.val ∧ lo.val ≤ lo'.val)) ↔ a.val * b.val ≤ c.val * d.val := by
  have e1 := product h hw
  have e2 := product h hw'
  obtain ⟨_, l1⟩ := limbs h hw
  obtain ⟨_, l2⟩ := limbs h hw'
  have b1 : lo.val < 2 ^ 64 := by rw [l1]; exact Nat.mod_lt _ (by decide)
  have b2 : lo'.val < 2 ^ 64 := by rw [l2]; exact Nat.mod_lt _ (by decide)
  rw [← e1, ← e2]
  generalize hi.val = x at *
  generalize lo.val = y at *
  generalize hi'.val = x' at *
  generalize lo'.val = y' at *
  omega

/-- The strict form of `lex_le_iff`. -/
theorem lex_lt_iff (h : Refines m) {a b c d hi lo hi' lo' : Std.U64}
    (hw : m.wide a b = ok (hi, lo)) (hw' : m.wide c d = ok (hi', lo')) :
    (hi.val < hi'.val ∨ (hi.val = hi'.val ∧ lo.val < lo'.val)) ↔ a.val * b.val < c.val * d.val := by
  have e1 := product h hw
  have e2 := product h hw'
  obtain ⟨_, l1⟩ := limbs h hw
  obtain ⟨_, l2⟩ := limbs h hw'
  have b1 : lo.val < 2 ^ 64 := by rw [l1]; exact Nat.mod_lt _ (by decide)
  have b2 : lo'.val < 2 ^ 64 := by rw [l2]; exact Nat.mod_lt _ (by decide)
  rw [← e1, ← e2]
  generalize hi.val = x at *
  generalize lo.val = y at *
  generalize hi'.val = x' at *
  generalize lo'.val = y' at *
  omega

end Headline.NetWide
