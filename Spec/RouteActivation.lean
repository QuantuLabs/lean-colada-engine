/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the activation depth of a collateral seed

Hand specification of the activation depth of a collateral seed
(programs/engine/src/oracle/route.rs:355, engine tree d8a4d29f): `activation_depth_quote_e6`,
as a Lean `module`. Integers only, nothing extracted.

A hand-written model: `Interface.RouteActivation` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace Spec.RouteActivation

/-- The quote value (six decimals) of `seed` collateral atoms at the low price `price` (Q64.64)
    with `decimals` collateral decimals, rounded down: `⌊seed · price · 10^6 / (10^decimals ·
    2^64)⌋`. -/
def seedValue (seed price decimals : Nat) : Nat :=
  seed * price * 1000000 / (10 ^ decimals * 2 ^ 64)

/-- The value credited at the 50 % collateral factor, rounded down:
    `⌊seedValue · 5000 / 10000⌋`. -/
def credited (seed price decimals : Nat) : Nat :=
  seedValue seed price decimals * 5000 / 10000

/-- `activation_depth_quote_e6` (route.rs:355): refused (`OutOfEnvelope`, read `none`) when the
    seed, the price or the normalized cap is zero or the collateral decimals are outside 6..9;
    otherwise the credited value of the seed, capped at the normalized cap `cap`. -/
def activationDepthQuoteE6 (seed price decimals cap : Nat) : Option Nat :=
  if seed = 0 ∨ price = 0 ∨ cap = 0 ∨ ¬ (6 ≤ decimals ∧ decimals ≤ 9) then none
  else some (if cap < credited seed price decimals then cap else credited seed price decimals)

/-- The refusal condition. -/
def refused (seed price decimals cap : Nat) : Prop :=
  seed = 0 ∨ price = 0 ∨ cap = 0 ∨ decimals < 6 ∨ 9 < decimals

theorem refused_iff (seed price decimals cap : Nat) :
    activationDepthQuoteE6 seed price decimals cap = none ↔ refused seed price decimals cap := by
  unfold activationDepthQuoteE6 refused
  by_cases h : seed = 0 ∨ price = 0 ∨ cap = 0 ∨ ¬ (6 ≤ decimals ∧ decimals ≤ 9)
  · rw [if_pos h]; simp only [true_iff]; omega
  · rw [if_neg h]; simp only [reduceCtorEq, false_iff]; omega

/-- Accepted: the credited value capped at `cap`. -/
theorem accepted {seed price decimals cap : Nat} (h : ¬ refused seed price decimals cap) :
    activationDepthQuoteE6 seed price decimals cap =
      some (min (credited seed price decimals) cap) := by
  unfold activationDepthQuoteE6
  unfold refused at h
  rw [if_neg (show ¬ (seed = 0 ∨ price = 0 ∨ cap = 0 ∨ ¬ (6 ≤ decimals ∧ decimals ≤ 9)) by omega)]
  congr 1
  by_cases hc : cap < credited seed price decimals
  · rw [if_pos hc]; omega
  · rw [if_neg hc]; omega

/-- The 50 % credit is the value halved, rounded down. -/
theorem credited_half (seed price decimals : Nat) :
    credited seed price decimals = seedValue seed price decimals / 2 := by
  unfold credited; omega

/-- An accepted activation depth is at most the cap. -/
theorem le_cap {seed price decimals cap v : Nat}
    (h : activationDepthQuoteE6 seed price decimals cap = some v) : v ≤ cap := by
  unfold activationDepthQuoteE6 at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    split at h <;> omega

/-- An accepted activation depth is at most half the seed's quote value at the low price. -/
theorem le_half_value {seed price decimals cap v : Nat}
    (h : activationDepthQuoteE6 seed price decimals cap = some v) :
    v ≤ seedValue seed price decimals / 2 := by
  rw [← credited_half]
  unfold activationDepthQuoteE6 at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    split at h <;> omega

/-- The seed's value does not decrease with the seed. -/
theorem seedValue_mono {seed seed' : Nat} (price decimals : Nat) (hs : seed ≤ seed') :
    seedValue seed price decimals ≤ seedValue seed' price decimals := by
  unfold seedValue
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))

/-- The seed's value does not decrease with the price. -/
theorem seedValue_mono_price (seed : Nat) {price price' : Nat} (decimals : Nat)
    (hp : price ≤ price') :
    seedValue seed price decimals ≤ seedValue seed price' decimals := by
  unfold seedValue
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))

/-- Two accepted activation depths of a seed and a larger seed, all else equal: the larger seed's
    depth is at least the smaller one's. -/
theorem mono_seed {seed seed' price decimals cap v v' : Nat} (hs : seed ≤ seed')
    (h : activationDepthQuoteE6 seed price decimals cap = some v)
    (h' : activationDepthQuoteE6 seed' price decimals cap = some v') : v ≤ v' := by
  have hr : ¬ refused seed price decimals cap := fun hr =>
    absurd ((refused_iff _ _ _ _).mpr hr) (by rw [h]; simp)
  have hr' : ¬ refused seed' price decimals cap := fun hr =>
    absurd ((refused_iff _ _ _ _).mpr hr) (by rw [h']; simp)
  rw [accepted hr, Option.some.injEq] at h
  rw [accepted hr', Option.some.injEq] at h'
  have hm := seedValue_mono price decimals hs
  simp only [credited_half] at h h'
  omega

/-- Two accepted activation depths at a price and a larger price, all else equal: the depth at
    the larger price is at least the other. -/
theorem mono_price {seed price price' decimals cap v v' : Nat} (hp : price ≤ price')
    (h : activationDepthQuoteE6 seed price decimals cap = some v)
    (h' : activationDepthQuoteE6 seed price' decimals cap = some v') : v ≤ v' := by
  have hr : ¬ refused seed price decimals cap := fun hr =>
    absurd ((refused_iff _ _ _ _).mpr hr) (by rw [h]; simp)
  have hr' : ¬ refused seed price' decimals cap := fun hr =>
    absurd ((refused_iff _ _ _ _).mpr hr) (by rw [h']; simp)
  rw [accepted hr, Option.some.injEq] at h
  rw [accepted hr', Option.some.injEq] at h'
  have hm := seedValue_mono_price seed decimals hp
  simp only [credited_half] at h h'
  omega

end Spec.RouteActivation
