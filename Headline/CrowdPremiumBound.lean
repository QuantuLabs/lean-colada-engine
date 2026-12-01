/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Headline.CrowdPremiumBooked

/-!
# The early returns of the crowd premium with the program's closure

The early returns of `crowd_premium_quote_e6_at` (`programs/engine/src/accounting/solvency.rs`,
program commit 5b65de6c) answer `(0, 0)` without calling the closure when the caller's flag
`certified` is set. `Headline.CrowdPremium.early_sound` shows them sound for a closure that adds
at most the notional of value; this file derives that bound for the closure the wrapper passes
(`Spec.CrowdPremiumClosure.ownAfter`) on the trades the wrapper certifies
(`certified = !increase || buy`, `programs/colada-wrapper/src/instructions/collateral_vnext.rs`,
`open_crowd_premium`):

* `ownAfter_certified_bound`: on a fresh Open, or an Increase of a buy, the value the closure
  adds to the own side's base, at the point, is at most the notional;
* `early_sound_closure`: an early return then answers what the full computation would;
* `early_certified`, `early_sound_certified`: below a field of 10,000 an early return happens
  only when `certified` is set, so with the flag the wrapper passes the bound follows from the
  call itself.

Statements on the specifications only. This file does not establish that the wrapper passes
this closure or this flag; that is read from the wrapper's source.
-/

@[expose] public section

namespace Headline.CrowdPremiumBound
open Spec.CrowdPremium Spec.CrowdPremiumClosure Headline.CrowdPremium
open RealSpec.IncreaseM (entryAfter)

/-! ## The early returns with the program's closure -/

/-- A ceiling quotient times its divisor covers the numerator. -/
theorem ceil_mul_ge (num den : Nat) (hd : 0 < den) : num ≤ entryAfter true num den * den := by
  unfold entryAfter
  simp only [↓reduceIte]
  have h := Nat.lt_mul_div_succ (num + den - 1) hd
  rw [Nat.mul_succ] at h
  rw [Nat.mul_comm]
  omega

/-- `A + B + 2` as `(A + 1) + (B + 1)`. -/
theorem add_two_split (A B : Nat) : A + B + 2 = A + 1 + (B + 1) := by omega

/-- Removing `A` from `own` and adding at most `A + B + 1` adds at most `B + 1`. -/
theorem sub_add_bound {own A Q B : Nat} (hA : A ≤ own) (hQ : Q ≤ A + B + 1) :
    own - A + Q - own ≤ B + 1 := by omega

/-- A base `a` of at most `B + 1`, where `B × p ≤ n × 2^64`, is worth at most `n` at the point
    `p`, for `p` below `2^64`. -/
theorem pointValue_le_notional {a n p B : Nat} (hp : p < 2 ^ 64) (hB : B * p ≤ n * 2 ^ 64)
    (ha : a ≤ B + 1) : pointValue a p ≤ n := by
  unfold pointValue
  have h1 : a * p ≤ (B + 1) * p := Nat.mul_le_mul_right p ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
  rw [two64] at hp hB ⊢
  omega

/-- On an Increase of a buy, the base the merged position books exceeds the source position's
    base by at most `B + 1`: with `merged · (S · p + n · e) ≥ (S + n) · e · p` (the entry price
    rounded up), `S · 2^64 < e · (A + 1)` and `n · 2^64 < p · (B + 1)`,
    `floor((S + n) · 2^64 / merged) ≤ A + B + 1`. -/
theorem increase_base_bound {S e n p M A B : Nat} (he : 0 < e) (hp : 0 < p)
    (hA : S * 2 ^ 64 < e * (A + 1)) (hB : n * 2 ^ 64 < p * (B + 1))
    (hceil : (S + n) * e * p ≤ M * (S * p + n * e)) (hM0 : 0 < M) :
    (S + n) * 2 ^ 64 / M ≤ A + B + 1 := by
  have h1 : S * 2 ^ 64 * p < e * (A + 1) * p := Nat.mul_lt_mul_of_pos_right hA hp
  have h2 : n * 2 ^ 64 * e < p * (B + 1) * e := Nat.mul_lt_mul_of_pos_right hB he
  have e1 : 2 ^ 64 * (S * p + n * e) = S * 2 ^ 64 * p + n * 2 ^ 64 * e := by
    rw [Nat.mul_add, Nat.mul_left_comm (2 ^ 64) S p, Nat.mul_left_comm (2 ^ 64) n e,
      Nat.mul_assoc S (2 ^ 64) p, Nat.mul_assoc n (2 ^ 64) e]
  have e2 : e * (A + 1) * p = e * p * (A + 1) := Nat.mul_right_comm e (A + 1) p
  have e3 : p * (B + 1) * e = e * p * (B + 1) := by
    rw [Nat.mul_right_comm p (B + 1) e, Nat.mul_comm p e]
  have e4 : e * p * (A + B + 2) = e * p * (A + 1) + e * p * (B + 1) := by
    rw [← Nat.mul_add, add_two_split]
  have h4 : 2 ^ 64 * (S * p + n * e) < e * p * (A + B + 2) := by
    rw [e1, e4, ← e2, ← e3]
    exact Nat.add_lt_add h1 h2
  rcases Nat.eq_zero_or_pos (S + n) with h0 | h0
  · rw [h0, Nat.zero_mul, Nat.zero_div]
    exact Nat.zero_le _
  · have h6 : (S + n) * (2 ^ 64 * (S * p + n * e)) < (S + n) * (e * p * (A + B + 2)) :=
      Nat.mul_lt_mul_of_pos_left h4 h0
    have h7 : (S + n) * e * p * (A + B + 2) ≤ M * (S * p + n * e) * (A + B + 2) :=
      Nat.mul_le_mul_right _ hceil
    have e5 : (S + n) * (e * p * (A + B + 2)) = (S + n) * e * p * (A + B + 2) := by
      rw [Nat.mul_assoc (S + n) e p, Nat.mul_assoc (S + n) (e * p) (A + B + 2),
        Nat.mul_assoc e p (A + B + 2)]
    have e6 : (S + n) * (2 ^ 64 * (S * p + n * e)) = (S + n) * 2 ^ 64 * (S * p + n * e) :=
      (Nat.mul_assoc (S + n) (2 ^ 64) (S * p + n * e)).symm
    have e7 : M * (S * p + n * e) * (A + B + 2) = (A + B + 2) * M * (S * p + n * e) := by
      rw [Nat.mul_comm (M * (S * p + n * e)) (A + B + 2), Nat.mul_assoc (A + B + 2) M]
    rw [e5, e6] at h6
    rw [e7] at h7
    have h9 : (S + n) * 2 ^ 64 < (A + B + 2) * M :=
      Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h6 h7)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM0).mpr h9)

/-- On the trades the wrapper certifies (`certified = !increase || buy`: a fresh Open, or an
    Increase of a buy), the value the closure adds to the own side's base, at the point, is at
    most the notional: `floor((oa − own) × point / 2^64) ≤ notional`, for a point below
    `2^64`. -/
theorem ownAfter_certified_bound (c : In) (hcert : (!c.increase || c.buy) = true)
    (hpt : c.point < 2 ^ 64) {own oa : Nat} (h : ownAfter c own = .ok oa) :
    pointValue (oa - own) c.point ≤ c.notional := by
  rcases Bool.eq_false_or_eq_true c.increase with hc | hc
  · have hb : c.buy = true := by
      rw [hc] at hcert
      cases hb : c.buy
      · rw [hb] at hcert; cases hcert
      · rfl
    obtain ⟨sz, entry, merged, -, hep, -, -, hent, hm, hsb, hoa, -⟩ := ownAfter_increase_ok hc h
    rw [hb] at hep
    obtain ⟨hme, -, -⟩ := RealSpec.IncreaseAt.entryPrice_ok hep
    have hent' : 0 < entry := Nat.pos_of_ne_zero hent
    have hnum : 0 < (sz.natAbs + c.notional) * entry * c.point := by
      rcases Nat.eq_zero_or_pos ((sz.natAbs + c.notional) * entry * c.point) with h0 | h0
      · rw [h0] at hme
        rw [hme, entryAfter_zero] at hm
        exact absurd hm (Nat.lt_irrefl 0)
      · exact h0
    have hp : 0 < c.point := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, Nat.mul_zero] at hnum
      exact absurd hnum (Nat.lt_irrefl 0))
    have hD : 0 < sz.natAbs * c.point + c.notional * entry := by
      rcases Nat.eq_zero_or_pos (sz.natAbs * c.point + c.notional * entry) with h0 | h0
      · rw [h0] at hme
        unfold entryAfter at hme
        simp only [↓reduceIte, Nat.add_zero, Nat.div_zero] at hme
        rw [hme] at hm
        exact absurd hm (Nat.lt_irrefl 0)
      · exact h0
    have hceil := ceil_mul_ge ((sz.natAbs + c.notional) * entry * c.point)
      (sz.natAbs * c.point + c.notional * entry) hD
    rw [← hme] at hceil
    have hq := increase_base_bound hent' hp (Nat.lt_mul_div_succ (sz.natAbs * 2 ^ 64) hent')
      (Nat.lt_mul_div_succ (c.notional * 2 ^ 64) hp) hceil hm
    have hadd : oa - own ≤ c.notional * 2 ^ 64 / c.point + 1 := by
      rw [hoa]
      exact sub_add_bound hsb hq
    exact pointValue_le_notional hpt (Nat.div_mul_le_self _ _) hadd
  · obtain ⟨hoa, -, -⟩ := ownAfter_open_ok hc h
    rw [hoa]
    unfold own1Open pointValue
    rw [Nat.add_sub_cancel_left]
    have h1 : c.notional * 2 ^ 64 / c.point * c.point ≤ c.notional * 2 ^ 64 :=
      Nat.div_mul_le_self _ _
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (2 ^ 64)]; exact h1)

/-- The early returns are sound for the program's closure: on the trades the wrapper certifies,
    when an early return answers `r` and the closure answers `oa` at the own side's base, `r` is
    `(0, 0)` and the full computation at `oa` charges 0 too. The bound that `early_sound` takes
    as a hypothesis is `ownAfter_certified_bound`. -/
theorem early_sound_closure (i : AtIn) (c : In) (hcert : (!c.increase || c.buy) = true)
    (hn : i.notional = c.notional) (hp : i.point = c.point) (hpt : c.point < 2 ^ 64)
    (hf : i.fieldBps < 10000) {r : Nat × Nat} (h : i.early = some r) {oa : Nat}
    (hoa : ownAfter c i.own = .ok oa) : r = (0, 0) ∧ i.after oa = .ok (0, oa) :=
  early_sound i hf h (by rw [hn, hp]; exact ownAfter_certified_bound c hcert hpt hoa)

/-- Below a field of 10,000, an early return happens only when `certified` is set. -/
theorem early_certified (i : AtIn) {r : Nat × Nat} (hf : i.fieldBps < 10000)
    (h : i.early = some r) : i.certified = true := by
  unfold AtIn.early at h
  rw [ite_eq_right (Nat.not_le.mpr hf)] at h
  cases hc : i.certified
  · simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · rfl

/-- The early returns are sound for the program's closure, from the caller's flag: when the
    call's `certified` is the wrapper's `!increase || buy` for the closure's captures, an early
    return answering `r`, with the closure answering `oa` at the own side's base, has `r = (0, 0)`
    and the full computation at `oa` charges 0 too. No bound on the closure is assumed. -/
theorem early_sound_certified (i : AtIn) (c : In) (hc : i.certified = (!c.increase || c.buy))
    (hn : i.notional = c.notional) (hp : i.point = c.point) (hpt : c.point < 2 ^ 64)
    (hf : i.fieldBps < 10000) {r : Nat × Nat} (h : i.early = some r) {oa : Nat}
    (hoa : ownAfter c i.own = .ok oa) : r = (0, 0) ∧ i.after oa = .ok (0, oa) :=
  early_sound_closure i c (by rw [← hc]; exact early_certified i hf h) hn hp hpt hf h hoa

end Headline.CrowdPremiumBound
