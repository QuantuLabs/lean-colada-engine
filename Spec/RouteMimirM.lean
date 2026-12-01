/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of `normalize_mimir_price_x64` and `pow10_u128` (module copy)

Module copy of `Spec/RouteMimir.lean`, for the Lean `module` proofs: the same declarations word
for word, in the namespace `RealSpec.RouteMimirM`.

Rust source: `oracle/route.rs` under `programs/engine/src` at commit 8f7606dd, as `Spec.RouteMimir`
gives it.

A hand-written model: `Interface.RouteMimir` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.RouteMimirM

/-- Matcher error code of `InvalidOraclePrice`. -/
def INVALID_ORACLE_PRICE : Nat := 8

/-- Matcher error code of `Overflow`. -/
def OVERFLOW : Nat := 2

/-- `pow10_u128` (route.rs:83): `10^exp`, refused (`Overflow`) when that does not fit in `u128`. -/
def pow10 (exp : Nat) : Except Nat Nat :=
  if 2 ^ 128 ≤ 10 ^ exp then .error OVERFLOW else .ok (10 ^ exp)

/-- The final check of `normalize_mimir_price_x64` (route.rs:54): the mantissa is non-zero and at
    most `u64::MAX` (`InvalidOraclePrice` otherwise). -/
def mantissaCheck (m : Nat) : Except Nat Nat :=
  if m = 0 then .error INVALID_ORACLE_PRICE
  else if 2 ^ 64 - 1 < m then .error INVALID_ORACLE_PRICE
  else .ok m

/-- `normalize_mimir_price_x64` (route.rs:33): the u64 mantissa of a Q64 price at a decimal
    exponent. Refused (`InvalidOraclePrice`) when the exponent differs from the expected one, lies
    outside `[-18, 18]`, or the price is zero; for a negative exponent, `Overflow` when
    `price · 10^|e|` does not fit in `u128`; then `⌊price · 10^|e| / 2^64⌋`,
    `⌊price / (2^64 · 10^e)⌋` or `⌊price / 2^64⌋` goes through `mantissaCheck`. -/
def normalizeMimir (price : Nat) (e expected : Int) : Except Nat Nat :=
  if e ≠ expected then .error INVALID_ORACLE_PRICE
  else if e < -18 ∨ 18 < e then .error INVALID_ORACLE_PRICE
  else if price = 0 then .error INVALID_ORACLE_PRICE
  else if e < 0 then
    (if 2 ^ 128 ≤ price * 10 ^ e.natAbs then .error OVERFLOW
     else mantissaCheck (price * 10 ^ e.natAbs / 2 ^ 64))
  else if 0 < e then mantissaCheck (price / (2 ^ 64 * 10 ^ e.natAbs))
  else mantissaCheck (price / 2 ^ 64)

set_option linter.deprecated false in
/-- An accepted mantissa is in `[1, 2^64 - 1]`. -/
theorem normalizeMimir_ok_range (price : Nat) (e expected : Int) (m : Nat)
    (h : normalizeMimir price e expected = .ok m) : 1 ≤ m ∧ m ≤ 2 ^ 64 - 1 := by
  have hc : ∀ x, mantissaCheck x = .ok m → 1 ≤ m ∧ m ≤ 2 ^ 64 - 1 := by
    intro x hx
    unfold mantissaCheck at hx
    by_cases h0 : x = 0
    · rw [if_pos h0] at hx; cases hx
    · by_cases h1 : 2 ^ 64 - 1 < x
      · rw [if_neg h0, if_pos h1] at hx; cases hx
      · rw [if_neg h0, if_neg h1] at hx; cases hx; omega
  unfold normalizeMimir at h
  by_cases h1 : e ≠ expected
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : e < -18 ∨ 18 < e
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : price = 0
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : e < 0
  · rw [if_pos h4] at h
    by_cases h5 : 2 ^ 128 ≤ price * 10 ^ e.natAbs
    · rw [if_pos h5] at h; cases h
    · rw [if_neg h5] at h; exact hc _ h
  · rw [if_neg h4] at h
    by_cases h6 : 0 < e
    · rw [if_pos h6] at h; exact hc _ h
    · rw [if_neg h6] at h; exact hc _ h

set_option linter.deprecated false in
/-- What an accepted floor implies about its inputs: the exponent is in `[-18, 18]`, and for a
    negative exponent `price · 10^|e|` fits in `u128`. -/
theorem normalizeMimir_ok_facts (price : Nat) (e expected : Int) (m : Nat)
    (h : normalizeMimir price e expected = .ok m) :
    -18 ≤ e ∧ e ≤ 18 ∧ (e < 0 → price * 10 ^ e.natAbs < 2 ^ 128) := by
  unfold normalizeMimir at h
  by_cases h1 : e ≠ expected
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : e < -18 ∨ 18 < e
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  refine ⟨by omega, by omega, fun hneg => ?_⟩
  by_cases h3 : price = 0
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3, if_pos hneg] at h
  by_cases h5 : 2 ^ 128 ≤ price * 10 ^ e.natAbs
  · rw [if_pos h5] at h; cases h
  · omega

/-- The division of `normalize_mimir_price_x64_ceil` is exact: `price · 10^|e|` is a multiple of
    `2^64` for a negative exponent, `price` a multiple of `2^64 · 10^e` otherwise. -/
def exactDiv (price : Nat) (e : Int) : Bool :=
  if e < 0 then decide (price * 10 ^ e.natAbs % 2 ^ 64 = 0)
  else decide (price % (2 ^ 64 * 10 ^ e.natAbs) = 0)

/-- `normalize_mimir_price_x64_ceil` (route.rs:61): the floor mantissa with its refusals; the floor
    itself when the division was exact, else the floor plus one, refused (`InvalidOraclePrice`)
    when that leaves `u64`. -/
def normalizeMimirCeil (price : Nat) (e expected : Int) : Except Nat Nat :=
  match normalizeMimir price e expected with
  | .error c => .error c
  | .ok f =>
    if exactDiv price e = true then .ok f
    else if 2 ^ 64 ≤ f + 1 then .error INVALID_ORACLE_PRICE
    else .ok (f + 1)

set_option linter.deprecated false in
/-- An accepted ceil is the accepted floor, or the floor plus one. -/
theorem normalizeMimirCeil_ok (price : Nat) (e expected : Int) (c : Nat)
    (h : normalizeMimirCeil price e expected = .ok c) :
    ∃ f, normalizeMimir price e expected = .ok f ∧ (c = f ∨ c = f + 1) := by
  unfold normalizeMimirCeil at h
  cases hf : normalizeMimir price e expected with
  | error x => rw [hf] at h; cases h
  | ok f =>
    rw [hf] at h
    change ((if exactDiv price e = true then .ok f
      else if 2 ^ 64 ≤ f + 1 then .error INVALID_ORACLE_PRICE else .ok (f + 1) : Except Nat Nat))
      = .ok c at h
    refine ⟨f, rfl, ?_⟩
    by_cases hx : exactDiv price e = true
    · rw [if_pos hx] at h; cases h; exact Or.inl rfl
    · rw [if_neg hx] at h
      by_cases h2 : 2 ^ 64 ≤ f + 1
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h; cases h; exact Or.inr rfl

end RealSpec.RouteMimirM
