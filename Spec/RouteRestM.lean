/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the cap arithmetic of the sampled collateral path (module copy)

Module copy of `Spec/RouteRest.lean`, for the Lean `module` proofs: the same declarations word
for word, in the namespace `RealSpec.RouteRestM`.

Rust source: `oracle/route.rs` and `oracle/caps.rs` under `programs/engine/src` at commit 8f7606dd,
as `Spec.RouteRest` gives it.

A hand-written model: `Interface.RouteRest` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.RouteRestM

/-- `u128::saturating_mul`. -/
def satMul (x y : Nat) : Nat := min (x * y) (2 ^ 128 - 1)

/-- `caps::sampled_caps` (caps.rs:39): the position cap and the shared FeedOI cap from a USDC6
    depth floor. -/
def sampledCaps (f : Nat) : Nat × Nat := (satMul f 1000 / 10000, satMul f 2500 / 10000)

/-- `caps::live_point_cap` (caps.rs:33): `floor * POINT_CAP_PARAMS[0]` (= 3), saturating. -/
def livePointCap (f : Nat) : Nat := satMul f 3

/-- `cap.min(u64::try_from(c).unwrap_or(u64::MAX))`: the cap lowered to `c`, where `c` above
    `u64::MAX` reads as `u64::MAX`. -/
def lowerCap (cap c : Nat) : Nat := min cap (min c (2 ^ 64 - 1))

theorem lowerCap_le (cap c : Nat) : lowerCap cap c ≤ cap := Nat.min_le_left _ _

theorem lowerCap_le_arg (cap c : Nat) : lowerCap cap c ≤ c := by
  unfold lowerCap
  generalize 2 ^ 64 - 1 = M
  omega

/-- The position cap never exceeds the shared FeedOI cap. -/
theorem sampledCaps_le (f : Nat) : (sampledCaps f).1 ≤ (sampledCaps f).2 := by
  unfold sampledCaps satMul
  exact Nat.div_le_div_right (by omega)

/-- The position cap is at most a tenth of the floor. -/
theorem sampledCaps_fst_le (f : Nat) : (sampledCaps f).1 ≤ f / 10 := by
  unfold sampledCaps satMul
  have e1 : f * 1000 / 10000 = f / 10 := Nat.mul_div_mul_right f 10 (by decide : 0 < 1000)
  rw [← e1]
  exact Nat.div_le_div_right (Nat.min_le_left _ _)

/-- The shared FeedOI cap is at most a quarter of the floor. -/
theorem sampledCaps_snd_le (f : Nat) : (sampledCaps f).2 ≤ f / 4 := by
  unfold sampledCaps satMul
  have e2 : f * 2500 / 10000 = f / 4 := Nat.mul_div_mul_right f 4 (by decide : 0 < 2500)
  rw [← e2]
  exact Nat.div_le_div_right (Nat.min_le_left _ _)

/-- The live point cap is at most three times the floor. -/
theorem livePointCap_le (f : Nat) : livePointCap f ≤ 3 * f := by
  unfold livePointCap satMul
  rw [Nat.mul_comm 3 f]
  exact Nat.min_le_left _ _

/-- Without saturation the position cap is a tenth of the floor and the shared cap a quarter. -/
theorem sampledCaps_exact (f : Nat) (h : f * 2500 ≤ 2 ^ 128 - 1) :
    sampledCaps f = (f / 10, f / 4) := by
  unfold sampledCaps satMul
  have h1 : min (f * 1000) (2 ^ 128 - 1) = f * 1000 :=
    Nat.min_eq_left (Nat.le_trans (Nat.mul_le_mul_left f (by decide : 1000 ≤ 2500)) h)
  rw [h1, Nat.min_eq_left h]
  have e1 : f * 1000 / 10000 = f / 10 := Nat.mul_div_mul_right f 10 (by decide : 0 < 1000)
  have e2 : f * 2500 / 10000 = f / 4 := Nat.mul_div_mul_right f 4 (by decide : 0 < 2500)
  rw [e1, e2]

/-- Without saturation the live point cap is three times the floor. -/
theorem livePointCap_exact (f : Nat) (h : f * 3 ≤ 2 ^ 128 - 1) : livePointCap f = 3 * f := by
  unfold livePointCap satMul
  rw [Nat.min_eq_left h, Nat.mul_comm]

end RealSpec.RouteRestM
