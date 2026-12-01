/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Headline.CrowdPremiumBooked

/-!
# The crowd premium's rounding and its free part

On the specification of `crowd_premium_quote_e6_at` (`programs/engine/src/accounting/
solvency.rs`, program commit 5b65de6c), `Spec.CrowdPremium`:

* `cost_area`, `first_atoms_free`: `floor(z1² / D) − floor(z0² / D)` differs from the exact area by
  less than one atom in either direction, and from an excess of 0 it stays 0 exactly while
  `z1² < D`; a split of a fill on a fixed curve pays the same total
  (`Headline.CrowdPremium.fills_telescope`);
* `accepted_free`, `premiumAt_accepted_free`, `premium_accepted_free`: a lead after the trade
  whose value is within the free part by the frozen rule's inequality
  `A1 × p × 10,000 ≤ B × h × 2^64` pays 0, on every path of `crowd_premium_quote_e6`'s
  specification (an exempt path, an early return, or after the closure's answer).

That the frozen rule's acceptance of an Open is that inequality is read from the previous rule's
text, not proven here; the lead after the trade is the one the closure books
(`Headline.CrowdPremiumBooked`).
-/

@[expose] public section

namespace Headline.CrowdPremiumRounding
open Spec.CrowdPremium Headline.CrowdPremium

/-- The premium `floor(z1² / D) − floor(z0² / D)` differs from the exact area `(z1² − z0²) / D` by
    less than one atom, in either direction. -/
theorem cost_area (z0 z1 D : Nat) (hD : 0 < D) (hz : z0 ≤ z1) :
    (z1 * z1 / D - z0 * z0 / D) * D < z1 * z1 - z0 * z0 + D ∧
      z1 * z1 - z0 * z0 < (z1 * z1 / D - z0 * z0 / D) * D + D := by
  have hab : z0 * z0 ≤ z1 * z1 := Nat.mul_le_mul hz hz
  generalize z1 * z1 = a at hab ⊢
  generalize z0 * z0 = b at hab ⊢
  have hq : b / D ≤ a / D := Nat.div_le_div_right hab
  have ha := Nat.div_add_mod' a D
  have hb := Nat.div_add_mod' b D
  have hra := Nat.mod_lt a hD
  have hrb := Nat.mod_lt b hD
  have hm : b / D * D ≤ a / D * D := Nat.mul_le_mul_right D hq
  rw [Nat.sub_mul]
  omega

/-- From an excess of 0, the premium stays 0 exactly while `z1² < D`. -/
theorem first_atoms_free (z1 D : Nat) (hD : 0 < D) :
    z1 * z1 / D - 0 * 0 / D = 0 ↔ z1 * z1 < D := by
  rw [Nat.zero_mul, Nat.zero_div, Nat.sub_zero]
  constructor
  · intro h
    have h1 := Nat.div_add_mod' (z1 * z1) D
    rw [h, Nat.zero_mul, Nat.zero_add] at h1
    have h2 := Nat.mod_lt (z1 * z1) hD
    rw [h1] at h2
    exact h2
  · exact Nat.div_eq_of_lt

/-- A quotient below another by cross-multiplication: `X × M ≤ Y × K` gives
    `floor(X / K) ≤ floor(Y / M)`. -/
theorem cross_div {X Y K M : Nat} (hK : 0 < K) (hM : 0 < M) (h : X * M ≤ Y * K) :
    X / K ≤ Y / M := by
  rw [Nat.le_div_iff_mul_le hM]
  have h1 : X / K * K ≤ X := Nat.div_mul_le_self X K
  have h2 : X / K * K * M ≤ X * M := Nat.mul_le_mul_right M h1
  have h3 : X / K * M * K ≤ Y * K := by
    rw [Nat.mul_right_comm]
    exact Nat.le_trans h2 h
  exact Nat.le_of_mul_le_mul_right h3 hK

/-- Accepted today, free: when the lead after the trade satisfies the frozen rule's inequality
    `A1 × p × 10,000 ≤ B × h × 2^64` for the rate `h` of the free lead `H = floor(B × h / 10,000)`,
    the computation after the closure charges 0. -/
theorem accepted_free (i : AtIn) {oa h : Nat} (hfree : i.free = backingShare i.backing h)
    (hacc : i.leadAfter oa * i.point * 10000 ≤ i.backing * h * 2 ^ 64) :
    i.after oa = .ok (0, oa) := by
  apply after_within_free
  rw [hfree]
  unfold pointValue backingShare
  exact cross_div (Nat.two_pow_pos 64) (by decide) hacc

/-- Accepted today, free, for `premiumAt`: when the closure answers `oa` on the own side's base and
    the lead after satisfies the frozen rule's inequality for the rate `h` of the free lead, the
    premium is 0, on an early return or after the closure's answer. -/
theorem premiumAt_accepted_free (i : AtIn) (g : Nat → Except Nat Nat) {oa h : Nat}
    (hg : g i.own = .ok oa) (hfree : i.free = backingShare i.backing h)
    (hacc : i.leadAfter oa * i.point * 10000 ≤ i.backing * h * 2 ^ 64) :
    ∃ r, premiumAt i g = .ok (0, r) := by
  cases he : i.early with
  | some r =>
    rw [premiumAt_early i g he, early_zero i he]
    exact ⟨0, rfl⟩
  | none =>
    rw [premiumAt_late i g he, hg]
    exact ⟨oa, accepted_free i hfree hacc⟩

/-- Accepted today, free, for `crowd_premium_quote_e6`'s specification: on the exempt paths the
    premium is 0; off them, when the closure answers `oa` on the own side's base and the lead
    after satisfies the frozen rule's inequality for the rate `h` of the free lead, the premium
    is 0. -/
theorem premium_accepted_free (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool)
    (g : Nat → Except Nat Nat) {oa h : Nat} (hg : g (topAt s buy n p b f cert).own = .ok oa)
    (hfree : (topAt s buy n p b f cert).free = backingShare b h)
    (hacc : (topAt s buy n p b f cert).leadAfter oa * p * 10000 ≤ b * h * 2 ^ 64) :
    ∃ r, premium s buy n p b f cert g = .ok (0, r) := by
  by_cases hx : Headline.CrowdPremiumBooked.Exempt s f
  · exact ⟨0, premium_exempt s buy n p b f cert g hx⟩
  · obtain ⟨hf, hs, hside⟩ := Headline.CrowdPremiumBooked.not_exempt hx
    rw [premium_eq s buy n p b f cert g hf hs hside]
    exact premiumAt_accepted_free _ g hg hfree hacc

/-! ## Concrete inputs -/

/-- The hypotheses of `accepted_free` hold on the Open of 100 at `2^32` on an empty market with a
    backing of 1,000,000 and a field of 500 bps, at the rate of its free lead. -/
theorem accepted_free_witness :
    (topAt ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 100 (2 ^ 32) 1000000 500 true).free =
        backingShare 1000000 (max 500 netCapBps) ∧
      (topAt ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 100 (2 ^ 32) 1000000 500 true).leadAfter
          (100 * 2 ^ 32) * 2 ^ 32 * 10000 ≤ 1000000 * max 500 netCapBps * 2 ^ 64 := by
  decide +kernel

/-- The hypotheses of `cost_area` and `first_atoms_free` at `z0 = 0`, `z1 = 3`, `D = 2`: the
    premium is 4, the area 4.5. -/
theorem cost_area_witness : 3 * 3 / 2 - 0 * 0 / 2 = 4 := by
  decide

/-- The hypotheses of `premium_accepted_free` hold together on the Open of 100 at `2^32` on an
    empty market with a backing of 1,000,000 and a field of 500 bps, without the certificate (no
    early return), with the closure of a fresh Open: the premium is 0 and the booked base
    `100 × 2^32`. -/
theorem premium_accepted_free_witness :
    (fun x => (.ok (x + 100 * 2 ^ 32) : Except Nat Nat))
        (topAt ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 100 (2 ^ 32) 1000000 500 false).own =
        .ok (100 * 2 ^ 32) ∧
      (topAt ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 100 (2 ^ 32) 1000000 500 false).free =
        backingShare 1000000 (max 500 netCapBps) ∧
      (topAt ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 100 (2 ^ 32) 1000000 500 false).leadAfter
          (100 * 2 ^ 32) * 2 ^ 32 * 10000 ≤ 1000000 * max 500 netCapBps * 2 ^ 64 ∧
      (premium ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 100 (2 ^ 32) 1000000 500 false
        (fun x => .ok (x + 100 * 2 ^ 32))).toOption = some (0, 100 * 2 ^ 32) := by
  refine ⟨rfl, ?_⟩
  decide +kernel

/-- A negative control: an Open of 10 USDC on the same market breaks the frozen rule's inequality
    at the rate of its free lead, and its premium is not 0. That the evaluation succeeds, with a
    premium above 0, is `premium_refused_today_pays_ok`. -/
theorem premium_refused_today_pays :
    ¬ (topAt ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 10000000 (2 ^ 32) 1000000 500 true).leadAfter
        (10000000 * 2 ^ 32) * 2 ^ 32 * 10000 ≤ 1000000 * max 500 netCapBps * 2 ^ 64 ∧
      (premium ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 10000000 (2 ^ 32) 1000000 500 true
        (fun x => .ok (x + 10000000 * 2 ^ 32))).toOption.map (fun r => r.1) ≠ some 0 := by
  decide +kernel

/-- The evaluation of the negative control `premium_refused_today_pays` succeeds: the Open of
    10 USDC on that market returns the premium 940,900,000, above 0, and the booked base
    `10,000,000 × 2^32`. -/
theorem premium_refused_today_pays_ok :
    ∃ c, premium ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 10000000 (2 ^ 32) 1000000 500 true
        (fun x => .ok (x + 10000000 * 2 ^ 32)) = .ok (c, 10000000 * 2 ^ 32) ∧ 0 < c := by
  have h : (premium ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 10000000 (2 ^ 32) 1000000 500 true
      (fun x => .ok (x + 10000000 * 2 ^ 32))).toOption = some (940900000, 10000000 * 2 ^ 32) := by
    decide +kernel
  refine ⟨940900000, ?_, by decide⟩
  revert h
  cases premium ⟨false, some ⟨0, 0⟩, false, 0, 0⟩ true 10000000 (2 ^ 32) 1000000 500 true
      (fun x => .ok (x + 10000000 * 2 ^ 32)) with
  | error e => intro h; cases h
  | ok r => intro h; cases h; rfl

end Headline.CrowdPremiumRounding
