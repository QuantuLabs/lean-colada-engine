/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CrowdPremium

/-!
# Headline theorems on the crowd premium

Stated on `Spec/CrowdPremium.lean` and carried to the extraction through
`Interface.CrowdPremium` (`accounting/solvency.rs` at the program source 5b65de6c, engine tree
35112c97). With `z = max(0, value(A) − H)` the excess of a lead `A` over the free lead `H` (values
rounded down) and `D = divisor × max(F, 1)`: the premium is `floor(z1² / D) − floor(z0² / D)`; it
is 0 on the exempt paths, on the early returns, whenever the lead does not grow and whenever the
lead after is worth at most `H`; the early returns are sound (a trade that adds at most `notional`
of value would pay 0 in full); it grows with the base after; it is refused (36) exactly when the
lead and its excess grow and `z1 ≥ 2^55` or the premium is `2^64` or more; a sequence of fills at
a fixed `D` pays a telescoping sum, exactly `floor(z_end² / D) − floor(z_start² / D)` when the
excess only grows (the same as one fill), at least that in any order, within one atom of the
exact area `(z_end² − z_start²) / D`. Every theorem on `AtIn`, `after` and `premiumAt` holds for
every shift and every divisor; `premium` is `premiumAt` at the shipped shift 0 and divisor 2.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit 5b65de6c, as
`Interface.CrowdPremium` gives it.

The theorems on the extraction take the `Refines` statements of `Interface.CrowdPremium` as
hypotheses; the extracted code and the proofs that it satisfies them are kept outside this
repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CrowdPremium
open Spec.CrowdPremium

/-! ## Arithmetic -/

theorem two64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl

/-- A value grows with the base. -/
theorem pv_mono {a b : Nat} (p : Nat) (h : a ≤ b) : pointValue a p ≤ pointValue b p :=
  Nat.div_le_div_right (Nat.mul_le_mul_right p h)

/-- The value of a sum is at most the sum of the values plus one atom. -/
theorem pv_add (a b p : Nat) : pointValue (a + b) p ≤ pointValue a p + pointValue b p + 1 := by
  unfold pointValue
  rw [Nat.add_mul, two64]
  generalize a * p = x
  generalize b * p = y
  omega

/-- A square over `D` grows with the excess. -/
theorem sq_mono {a b : Nat} (D : Nat) (h : a ≤ b) : a * a / D ≤ b * b / D :=
  Nat.div_le_div_right (Nat.mul_le_mul h h)

/-- A share grows with its basis points. -/
theorem share_mono (b : Nat) {f g : Nat} (h : f ≤ g) : backingShare b f ≤ backingShare b g :=
  Nat.div_le_div_right (Nat.mul_le_mul_left b h)

/-! ## The premium after the closure answered -/

/-- The free lead is at least the floor `F`. -/
theorem floor_le_free (i : AtIn) : i.floor ≤ i.free := by
  unfold AtIn.free AtIn.floor
  split
  · exact Nat.le_refl _
  · exact share_mono _ (Nat.le_max_left _ _)

/-- The other side counts at least shifted right by `shift`. -/
theorem shifted_le_credit (i : AtIn) : i.other / 2 ^ i.shift ≤ i.credit := by
  unfold AtIn.credit
  split
  · exact Nat.le_refl _
  · exact Nat.div_le_self _ _

/-- At shift 0 the other side counts in full, in both regimes. -/
theorem credit_shift_zero (i : AtIn) (h : i.shift = 0) : i.credit = i.other := by
  unfold AtIn.credit
  rw [h, Nat.pow_zero, Nat.div_one]
  split <;> rfl

/-- At divisor 2 the width is twice the floor, at least 2. -/
theorem width_divisor_two (i : AtIn) (h : i.divisor = 2) : i.width = 2 * max i.floor 1 := by
  unfold AtIn.width; rw [h]

/-- The premium formula: `floor(z1² / D) − floor(z0² / D)`. -/
theorem cost_eq (i : AtIn) (oa : Nat) :
    i.cost oa = (pointValue (i.leadAfter oa) i.point - i.free) *
        (pointValue (i.leadAfter oa) i.point - i.free) / (i.divisor * max i.floor 1) -
      (pointValue i.leadBefore i.point - i.free) * (pointValue i.leadBefore i.point - i.free) /
        (i.divisor * max i.floor 1) := rfl

theorem leadAfter_mono (i : AtIn) {oa oa' : Nat}
    (h : oa ≤ oa') : i.leadAfter oa ≤ i.leadAfter oa' := by
  unfold AtIn.leadAfter; omega

theorem excessAfter_mono (i : AtIn) {oa oa' : Nat} (h : oa ≤ oa') :
    i.excessAfter oa ≤ i.excessAfter oa' := by
  unfold AtIn.excessAfter
  have := pv_mono i.point (leadAfter_mono i h)
  omega

theorem excess_le_of_lead_le (i : AtIn) {oa : Nat} (h : i.leadAfter oa ≤ i.leadBefore) :
    i.excessAfter oa ≤ i.excessBefore := by
  unfold AtIn.excessAfter AtIn.excessBefore AtIn.valueBefore
  have := pv_mono i.point h
  omega

theorem cost_zero_of_le (i : AtIn) {oa : Nat} (h : i.excessAfter oa ≤ i.excessBefore) :
    i.cost oa = 0 := by
  unfold AtIn.cost
  have := sq_mono i.width h
  omega

/-- The premium grows with the base after. -/
theorem cost_mono (i : AtIn) {oa oa' : Nat} (h : oa ≤ oa') : i.cost oa ≤ i.cost oa' := by
  unfold AtIn.cost
  have := sq_mono i.width (excessAfter_mono i h)
  omega

/-- The lead does not grow: no premium, the base after returned. -/
theorem after_no_growth (i : AtIn) {oa : Nat} (h : i.leadAfter oa ≤ i.leadBefore) :
    i.after oa = .ok (0, oa) := by
  unfold AtIn.after
  rw [ite_eq_left h]

/-- The lead after is worth at most the free lead `H`: no premium. -/
theorem after_within_free (i : AtIn) {oa : Nat} (h : pointValue (i.leadAfter oa) i.point ≤ i.free) :
    i.after oa = .ok (0, oa) := by
  unfold AtIn.after
  by_cases h1 : i.leadAfter oa ≤ i.leadBefore
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    have h2 : i.excessAfter oa ≤ i.excessBefore := by unfold AtIn.excessAfter; omega
    rw [ite_eq_left h2]

/-- Every premium charged is `floor(z1² / D) − floor(z0² / D)`, and the base after is the
    closure's. -/
theorem after_ok (i : AtIn) {oa p b : Nat} (h : i.after oa = .ok (p, b)) :
    p = i.cost oa ∧ b = oa := by
  unfold AtIn.after at h
  by_cases h1 : i.leadAfter oa ≤ i.leadBefore
  · rw [ite_eq_left h1] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [← h.1, cost_zero_of_le i (excess_le_of_lead_le i h1)], h.2.symm⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : i.excessAfter oa ≤ i.excessBefore
    · rw [ite_eq_left h2] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [← h.1, cost_zero_of_le i h2], h.2.symm⟩
    · rw [ite_eq_right h2] at h
      by_cases h3 : 2 ^ 55 ≤ i.excessAfter oa
      · rw [ite_eq_left h3] at h; cases h
      · rw [ite_eq_right h3] at h
        by_cases h4 : 2 ^ 64 ≤ i.cost oa
        · rw [ite_eq_left h4] at h; cases h
        · rw [ite_eq_right h4] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, h.2.symm⟩

/-- The refusal, exactly: `ExecutionBoundsExceeded` (36) when the lead and its excess grow and the
    excess after is `2^55` or more or the premium `2^64` or more; no other refusal. -/
theorem after_error (i : AtIn) {oa e : Nat} :
    i.after oa = .error e ↔ e = executionBoundsExceeded ∧ i.leadBefore < i.leadAfter oa ∧
      i.excessBefore < i.excessAfter oa ∧ (2 ^ 55 ≤ i.excessAfter oa ∨ 2 ^ 64 ≤ i.cost oa) := by
  unfold AtIn.after
  by_cases h1 : i.leadAfter oa ≤ i.leadBefore
  · rw [ite_eq_left h1]
    constructor
    · intro h; cases h
    · intro h; omega
  · rw [ite_eq_right h1]
    by_cases h2 : i.excessAfter oa ≤ i.excessBefore
    · rw [ite_eq_left h2]
      constructor
      · intro h; cases h
      · intro h; omega
    · rw [ite_eq_right h2]
      by_cases h3 : 2 ^ 55 ≤ i.excessAfter oa
      · rw [ite_eq_left h3]
        constructor
        · intro h
          cases h
          exact ⟨rfl, by omega, by omega, Or.inl h3⟩
        · intro h; rw [h.1]
      · rw [ite_eq_right h3]
        by_cases h4 : 2 ^ 64 ≤ i.cost oa
        · rw [ite_eq_left h4]
          constructor
          · intro h
            cases h
            exact ⟨rfl, by omega, by omega, Or.inr h4⟩
          · intro h; rw [h.1]
        · rw [ite_eq_right h4]
          constructor
          · intro h; cases h
          · intro h; omega

/-- A larger base after is refused whenever a smaller one is. -/
theorem after_error_mono (i : AtIn) {oa oa' e : Nat} (h : oa ≤ oa') (h1 : i.after oa = .error e) :
    i.after oa' = .error e := by
  rw [after_error] at h1 ⊢
  have l := leadAfter_mono i h
  have x := excessAfter_mono i h
  have c := cost_mono i h
  omega

/-- The premium grows with the base after, when both land. -/
theorem after_mono (i : AtIn) {oa oa' p p' b b' : Nat} (h : oa ≤ oa') (h1 : i.after oa = .ok (p, b))
    (h2 : i.after oa' = .ok (p', b')) : p ≤ p' := by
  rw [(after_ok i h1).1, (after_ok i h2).1]
  exact cost_mono i h

/-- A fill that stays on one plateau of `floor(z² / D)` (below `2^55`) pays nothing. -/
theorem after_plateau (i : AtIn) {oa : Nat}
    (h : i.excessAfter oa * i.excessAfter oa / i.width ≤ i.excessBefore * i.excessBefore / i.width)
    (h55 : i.excessAfter oa < 2 ^ 55) : i.after oa = .ok (0, oa) := by
  have hc : i.cost oa = 0 := by unfold AtIn.cost; omega
  unfold AtIn.after
  by_cases h1 : i.leadAfter oa ≤ i.leadBefore
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : i.excessAfter oa ≤ i.excessBefore
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right (by omega), hc, ite_eq_right (by omega)]

/-! ## The early returns and `premiumAt` -/

/-- An early return answers `(0, 0)`. -/
theorem early_zero (i : AtIn) {r : Nat × Nat} (h : i.early = some r) : r = (0, 0) := by
  unfold AtIn.early at h
  split at h
  · exact (Option.some.inj h).symm
  · split at h
    · exact (Option.some.inj h).symm
    · split at h
      · exact (Option.some.inj h).symm
      · cases h

/-- The two certificates of an early return (field below 10,000) give `V0 + notional < H`. -/
theorem early_bound (i : AtIn) {r : Nat × Nat} (hf : i.fieldBps < 10000) (h : i.early = some r) :
    i.valueBefore + i.notional < i.free := by
  unfold AtIn.early at h
  rw [ite_eq_right (by omega)] at h
  by_cases hz : (i.certified && decide (i.notional < i.floor) &&
      decide (pointValue (i.own - i.other / 2 ^ i.shift) i.point < i.floor - i.notional)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨⟨_, hn⟩, hv⟩ := hz
    have h1 : i.valueBefore ≤ pointValue (i.own - i.other / 2 ^ i.shift) i.point := by
      unfold AtIn.valueBefore AtIn.leadBefore
      have := shifted_le_credit i
      exact pv_mono _ (by omega)
    have h2 := floor_le_free i
    omega
  · rw [ite_eq_right hz] at h
    by_cases h2 : (i.certified && decide (i.valueBefore + i.notional < i.free)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.2
    · rw [ite_eq_right h2] at h
      cases h

/-- The early returns are sound: when the trade adds at most `notional` of value to its side
    (`value(own after − own) ≤ notional`, the certificate of `certified`), the full computation
    would also charge 0. -/
theorem early_sound (i : AtIn) {r : Nat × Nat} {oa : Nat} (hf : i.fieldBps < 10000)
    (h : i.early = some r) (hadd : pointValue (oa - i.own) i.point ≤ i.notional) :
    r = (0, 0) ∧ i.after oa = .ok (0, oa) := by
  refine ⟨early_zero i h, after_within_free i ?_⟩
  have hb := early_bound i hf h
  have hl : i.leadAfter oa ≤ i.leadBefore + (oa - i.own) := by
    unfold AtIn.leadAfter AtIn.leadBefore; omega
  have h1 := pv_mono i.point hl
  have h2 := pv_add i.leadBefore (oa - i.own) i.point
  unfold AtIn.valueBefore at hb
  omega

/-- An early return does not call the closure. -/
theorem premiumAt_early (i : AtIn) (g : Nat → Except Nat Nat) {r : Nat × Nat}
    (h : i.early = some r) : premiumAt i g = .ok r := by
  unfold premiumAt; rw [h]

/-- Without an early return, the closure's error, or `after` of its answer. -/
theorem premiumAt_late (i : AtIn) (g : Nat → Except Nat Nat) (h : i.early = none) :
    premiumAt i g = match g i.own with
      | .error e => .error e
      | .ok oa => i.after oa := by
  unfold premiumAt; rw [h]; rfl

/-- `premiumAt` refuses exactly with the closure's error or a refusal of `after`. -/
theorem premiumAt_error (i : AtIn) (g : Nat → Except Nat Nat) (e : Nat) :
    premiumAt i g = .error e ↔ i.early = none ∧
      (g i.own = .error e ∨ ∃ oa, g i.own = .ok oa ∧ i.after oa = .error e) := by
  unfold premiumAt
  cases he : i.early with
  | some r =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | none =>
    cases hg : g i.own with
    | error e' =>
      constructor
      · intro h; cases h; exact ⟨rfl, Or.inl rfl⟩
      · intro h
        rcases h.2 with h2 | ⟨_, h2, _⟩
        · cases h2; rfl
        · cases h2
    | ok oa =>
      constructor
      · intro h; exact ⟨rfl, Or.inr ⟨oa, rfl, h⟩⟩
      · intro h
        rcases h.2 with h2 | ⟨oa', h2, h3⟩
        · cases h2
        · cases h2; exact h3

/-- Every premium `premiumAt` charges is 0 on an early return, else
    `floor(z1² / D) − floor(z0² / D)` of the closure's answer. -/
theorem premiumAt_ok (i : AtIn) (g : Nat → Except Nat Nat) {p b : Nat}
    (h : premiumAt i g = .ok (p, b)) :
    (∃ r, i.early = some r ∧ p = 0 ∧ b = 0) ∨
      (i.early = none ∧ g i.own = .ok b ∧ p = i.cost b) := by
  unfold premiumAt at h
  cases he : i.early with
  | some r =>
    rw [he] at h
    have := early_zero i he
    subst this
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨(0, 0), rfl, h.1.symm, h.2.symm⟩
  | none =>
    rw [he] at h
    cases hg : g i.own with
    | error e => rw [hg] at h; cases h
    | ok oa =>
      rw [hg] at h
      have := after_ok i h
      exact Or.inr ⟨rfl, by rw [this.2], by rw [this.1, this.2]⟩

/-- The premium grows with the closure's answer (the base after), when both land. -/
theorem premiumAt_mono (i : AtIn) {oa oa' p p' b b' : Nat} (h : oa ≤ oa')
    (h1 : premiumAt i (fun _ => .ok oa) = .ok (p, b))
    (h2 : premiumAt i (fun _ => .ok oa') = .ok (p', b')) : p ≤ p' := by
  rcases premiumAt_ok i _ h1 with ⟨r, he, hp, _⟩ | ⟨he1, hb, hp⟩
  · rw [hp]; exact Nat.zero_le _
  · rcases premiumAt_ok i _ h2 with ⟨r', he', _, _⟩ | ⟨_, hb', hp'⟩
    · rw [he1] at he'; cases he'
    · cases hb; cases hb'
      rw [hp, hp']; exact cost_mono i h

/-! ## The entry point `premium` -/

/-- The exempt paths: a field of 10,000 or more, a secure reference, or no side block outside an
    empty Live book: no premium, the closure not called. -/
theorem premium_exempt (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool)
    (g : Nat → Except Nat Nat)
    (h : 10000 ≤ f ∨ s.secure = true ∨ (s.side = none ∧ s.emptyLive = false)) :
    premium s buy n p b f cert g = .ok (0, 0) := by
  unfold premium
  by_cases h1 : 10000 ≤ f
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : s.secure = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      rcases h with h | h | ⟨h3, h4⟩
      · exact absurd h h1
      · exact absurd h h2
      · rw [h3]; simp only [h4, Bool.false_eq_true, ↓reduceIte]

/-- The arguments `premium` gives `premiumAt`: the side block (empty when absent), the shipped
    shift 0 and divisor 2. -/
def topAt (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool) : AtIn :=
  ⟨s.side.getD ⟨0, 0⟩, s.grossBase, s.grossEntry, buy, n, p, b, f, cert, shippedShift,
    shippedDivisor⟩

/-- Off the exempt paths, `premium` is `premiumAt` at the shipped constants. -/
theorem premium_eq (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool) (g : Nat → Except Nat Nat)
    (hf : ¬ 10000 ≤ f) (hs : s.secure = false) (hside : (s.side.isSome || s.emptyLive) = true) :
    premium s buy n p b f cert g = premiumAt (topAt s buy n p b f cert) g := by
  unfold premium topAt
  rw [ite_eq_right hf]
  simp only [hs, Bool.false_eq_true, ↓reduceIte]
  cases h1 : s.side with
  | some x => rfl
  | none =>
    have : s.emptyLive = true := by simpa [h1] using hside
    simp only [this, ↓reduceIte]
    rfl

/-- At the shipped constants the other side counts in full and the width is `2 × max(F, 1)`. -/
theorem topAt_shipped (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool) :
    (topAt s buy n p b f cert).credit = (topAt s buy n p b f cert).other ∧
      (topAt s buy n p b f cert).width = 2 * max (topAt s buy n p b f cert).floor 1 :=
  ⟨credit_shift_zero _ rfl, width_divisor_two _ rfl⟩

/-! ## Telescoping -/

/-- The premium of a fill that moves the excess from `z` to `z'` at the width `D`. -/
def stepCost (D z z' : Nat) : Nat := z' * z' / D - z * z / D

theorem cost_eq_step (i : AtIn) (oa : Nat) :
    i.cost oa = stepCost i.width i.excessBefore (i.excessAfter oa) := rfl

/-- The sum of the premiums of fills whose excesses run `z, z₁, …, zₙ`, each fill starting where
    the previous one ended. -/
def chainCost (D : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | z, z' :: zs => stepCost D z z' + chainCost D z' zs

/-- The last excess of a run (its start when it is empty). -/
def last : Nat → List Nat → Nat
  | z, [] => z
  | _, z' :: zs => last z' zs

/-- The excesses never go down. -/
def Rising : Nat → List Nat → Prop
  | _, [] => True
  | z, z' :: zs => z ≤ z' ∧ Rising z' zs

theorem rising_last {z : Nat} {zs : List Nat} (h : Rising z zs) : z ≤ last z zs := by
  induction zs generalizing z with
  | nil => exact Nat.le_refl _
  | cons z' zs ih =>
    exact Nat.le_trans h.1 (ih h.2)

/-- Rising excesses: the fills pay `floor(z_end² / D) − floor(z_start² / D)` in total, as one fill
    from `z_start` to `z_end` would. -/
theorem chainCost_rising (D z : Nat) (zs : List Nat) (h : Rising z zs) :
    chainCost D z zs = stepCost D z (last z zs) := by
  induction zs generalizing z with
  | nil => simp [chainCost, last, stepCost]
  | cons z' zs ih =>
    simp only [chainCost, last]
    rw [ih z' h.2]
    have h1 := sq_mono D h.1
    have h2 := sq_mono D (rising_last h.2)
    unfold stepCost
    generalize z * z / D = a at *
    generalize z' * z' / D = b at *
    generalize last z' zs * last z' zs / D = c at *
    omega

/-- In any order the fills pay at least `floor(z_end² / D) − floor(z_start² / D)`. -/
theorem chainCost_ge (D z : Nat) (zs : List Nat) : stepCost D z (last z zs) ≤ chainCost D z zs := by
  induction zs generalizing z with
  | nil => simp [chainCost, last, stepCost]
  | cons z' zs ih =>
    simp only [chainCost, last]
    have := ih z'
    unfold stepCost at this ⊢
    generalize z * z / D = a at *
    generalize z' * z' / D = b at *
    generalize last z' zs * last z' zs / D = c at *
    omega

/-- One atom: `floor(z'² / D) − floor(z² / D)` differs from the exact area `(z'² − z²) / D` by less
    than one atom, in either direction. -/
theorem stepCost_area (D z z' : Nat) (hD : 0 < D) (h : z ≤ z') :
    D * stepCost D z z' < z' * z' - z * z + D ∧ z' * z' - z * z < D * (stepCost D z z' + 1) := by
  unfold stepCost
  have hq : z * z / D ≤ z' * z' / D := sq_mono D h
  have hm : D * (z * z / D) ≤ D * (z' * z' / D) := Nat.mul_le_mul_left D hq
  have h1 := Nat.div_add_mod (z * z) D
  have h2 := Nat.div_add_mod (z' * z') D
  have h3 := Nat.mod_lt (z * z) hD
  have h4 := Nat.mod_lt (z' * z') hD
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_one]
  generalize D * (z * z / D) = a at *
  generalize D * (z' * z' / D) = b at *
  generalize z * z % D = r at *
  generalize z' * z' % D = r' at *
  generalize z * z = x at *
  generalize z' * z' = y at *
  omega

/-- Fills at the width `D`, chained: each starts at the excess the previous one ended at. -/
def Chained (D : Nat) : Nat → List (AtIn × Nat) → Prop
  | _, [] => True
  | z, f :: fs => f.1.width = D ∧ f.1.excessBefore = z ∧ Chained D (f.1.excessAfter f.2) fs

/-- The excesses a sequence of fills ends at. -/
def ends (fs : List (AtIn × Nat)) : List Nat := fs.map (fun f => f.1.excessAfter f.2)

/-- The premiums of a sequence of fills (an `AtIn` and the base after), summed; the first refusal
    stops it. -/
def payAll : List (AtIn × Nat) → Except Nat Nat
  | [] => .ok 0
  | f :: fs =>
    match f.1.after f.2 with
    | .error e => .error e
    | .ok (p, _) =>
      match payAll fs with
      | .error e => .error e
      | .ok t => .ok (p + t)

/-- A chained sequence of fills that all land pays `chainCost`. -/
theorem payAll_chain (D z : Nat) (fs : List (AtIn × Nat)) (t : Nat) (hc : Chained D z fs)
    (h : payAll fs = .ok t) : t = chainCost D z (ends fs) := by
  induction fs generalizing z t with
  | nil =>
    simp only [payAll, Except.ok.injEq] at h
    simp [h, ends, chainCost]
  | cons f fs ih =>
    obtain ⟨hw, hb, hc'⟩ := hc
    simp only [payAll] at h
    cases ha : f.1.after f.2 with
    | error e => rw [ha] at h; cases h
    | ok pb =>
      obtain ⟨p, b⟩ := pb
      rw [ha] at h
      cases hr : payAll fs with
      | error e => rw [hr] at h; cases h
      | ok t' =>
        rw [hr] at h
        simp only [Except.ok.injEq] at h
        have hp := (after_ok f.1 ha).1
        rw [← h, ih _ t' hc' hr, hp, cost_eq_step, hw, hb]
        rfl

/-- Telescoping: a chained sequence of fills at a fixed `D` whose excess only grows pays in total
    `floor(z_end² / D) − floor(z_start² / D)`, the premium of one fill from `z_start` to
    `z_end`; in any order it pays at least that. -/
theorem fills_telescope (D z : Nat) (fs : List (AtIn × Nat)) (t : Nat) (hc : Chained D z fs)
    (h : payAll fs = .ok t) :
    stepCost D z (last z (ends fs)) ≤ t ∧
      (Rising z (ends fs) → t = stepCost D z (last z (ends fs))) := by
  rw [payAll_chain D z fs t hc h]
  exact ⟨chainCost_ge D z _, chainCost_rising D z _⟩

/-! ## `backing_share` on every input -/

/-- `backingShareAny` is `floor(B × bps / 10,000)` whenever that is below `2^64`. -/
theorem backingShareAny_eq (b bps : Nat) (h : b * bps / 10000 < 2 ^ 64) :
    backingShareAny b bps = some (backingShare b bps) := by
  have key : b * bps / 10000 = b / 10000 * bps + b % 10000 * bps / 10000 := by
    have e : b * bps = 10000 * (b / 10000 * bps) + b % 10000 * bps := by
      conv_lhs => rw [← Nat.div_add_mod b 10000]
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, Nat.mul_add_div (by decide)]
  have hq : b / 10000 * bps < 2 ^ 64 :=
    lt_of_le_of_lt (by rw [key]; exact Nat.le_add_right _ _) h
  unfold backingShareAny backingShare
  rw [Nat.mod_eq_of_lt hq, ← key, ite_eq_left h]

/-- At most 10,000 bps, `floor(B × bps / 10,000)` is at most `B`. -/
theorem backingShare_le (b bps : Nat) (h : bps ≤ 10000) : backingShare b bps ≤ b := by
  unfold backingShare
  calc b * bps / 10000 ≤ b * 10000 / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
    _ = b := Nat.mul_div_cancel b (by decide)

/-! ## Carried to the extraction -/

/-- A call of the extracted `crowd_premium_quote_e6_at` that lands: its arguments, no early
    return, its closure (any type, any instance, any value) answering the base after `v` at the own
    side's base, and its answer `Ok (p, b)`. -/
structure Landed (m : Interface.CrowdPremium.Model) where
  side : m.S
  gross_base : Std.U128
  gross_entry : Std.U64
  buy : Bool
  notional : Std.U64
  point : Std.U64
  backing : Std.U64
  field_bps : Std.U16
  certified : Bool
  shift : Std.U32
  divisor : Std.U64
  v : Std.U128
  p : Std.U64
  b : Std.U128
  T : Type
  inst : core.ops.function.FnOnce T Std.U128 (core.result.Result Std.U128 m.E)
  own_after : T
  hs : shift.val < 128
  hd : divisor.val ≠ 0
  early : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
    divisor).early = none
  closure : ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
    field_bps certified shift divisor).own → inst.call_once own_after x = ok (.Ok v)
  answer : m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
    field_bps certified own_after shift divisor = ok (.Ok (p, b))

/-- A landed call's arguments as numbers. -/
def Landed.i {m : Interface.CrowdPremium.Model} (f : Landed m) : AtIn :=
  m.atIn f.side f.gross_base f.gross_entry f.buy f.notional f.point f.backing f.field_bps
    f.certified f.shift f.divisor

section Carried
open Interface.CrowdPremium
variable {m : Model} (hm : Refines m) {T0 : Type}
  (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E))
include hm

/-- On the extraction: on the exempt paths `crowd_premium_quote_e6` answers `Ok (0, 0)`, whatever
    the closure. -/
theorem extracted_exempt (s : m.M) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (own_after : T0)
    (h : 10000 ≤ field_bps.val ∨ m.secure s = true ∨ (m.side s = none ∧ m.emptyLive s = false)) :
    m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified own_after =
      ok (.Ok (0#u64, 0#u128)) :=
  hm.premium_exempt inst s buy notional point backing field_bps certified own_after h

/-- On the extraction, at every shift below 128 and every nonzero divisor: an early return of
    `crowd_premium_quote_e6_at` answers `Ok (0, 0)`, whatever the closure answers. -/
theorem extracted_at_early (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64) (buy : Bool)
    (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool) (own_after : T0)
    (shift : Std.U32) (divisor : Std.U64) (c : core.result.Result Std.U128 m.E)
    (hs : shift.val < 128) (hd : divisor.val ≠ 0) {r : Nat × Nat}
    (he : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = some r) :
    ∃ v, m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
      field_bps certified own_after shift divisor = ok (.Ok v) ∧ rd v = (0, 0) := by
  have hr := hm.premium_at inst side gross_base gross_entry buy notional point backing field_bps
    certified own_after shift divisor c hs hd (fun h => by rw [he] at h; cases h)
  rw [← early_zero _ he]
  exact hr.spec_ok (premiumAt_early _ _ he)

/-- On the extraction, at every shift below 128 and every nonzero divisor: when the closure
    answers the base after `v`, `crowd_premium_quote_e6_at` answers `Ok (C, v)` with
    `C = floor(z1² / D) − floor(z0² / D)`, or refuses with 36 exactly when the lead and its excess
    grow and `z1 ≥ 2^55` or `C ≥ 2^64`; `C` is 0 when the lead does not grow or is worth at most
    `H` after. -/
theorem extracted_at_after (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0) (shift : Std.U32) (divisor : Std.U64) (v : Std.U128)
    (hs : shift.val < 128) (hd : divisor.val ≠ 0)
    (he : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = none)
    (hc : ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).own → inst.call_once own_after x = ok (.Ok v)) :
    let i := m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor
    Interface.Refines m.code
      (m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor) rd (i.after v.val) := by
  intro i
  have hr := hm.premium_at inst side gross_base gross_entry buy notional point backing field_bps
    certified own_after shift divisor (.Ok v) hs hd (fun _ => hc)
  rw [premiumAt_late _ _ he] at hr
  exact hr

/-- On the extraction: `crowd_premium_quote_e6` off its exempt paths is
    `crowd_premium_quote_e6_at`'s specification at the shipped shift 0 and divisor 2. -/
theorem extracted_premium (s : m.M) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (own_after : T0) (c : core.result.Result Std.U128 m.E)
    (hf : ¬ 10000 ≤ field_bps.val) (hs : m.secure s = false)
    (hside : ((m.side s).isSome || m.emptyLive s) = true)
    (hc : (m.topIn s buy notional point backing field_bps certified).early = none →
      ∀ x : Std.U128, x.val = (m.topIn s buy notional point backing field_bps certified).own →
        inst.call_once own_after x = ok c) :
    Interface.Refines m.code
      (m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified own_after) rd
      (premiumAt (topAt (m.solv s) buy notional.val point.val backing.val field_bps.val certified)
        (fun _ => m.readC c)) := by
  have hr := hm.premium inst s buy notional point backing field_bps certified own_after c
    (fun _ _ _ => hc)
  have hside' : ((m.solv s).side.isSome || (m.solv s).emptyLive) = true := by
    simpa [Model.solv] using hside
  rw [premium_eq _ _ _ _ _ _ _ _ hf hs hside'] at hr
  exact hr

/-- On the extraction, at every shift below 128 and every nonzero divisor, for every closure, with
    no hypothesis on it: when no early return applies, `crowd_premium_quote_e6_at` fails with the
    error of its closure's call at the own side's base when that call fails, and does not return
    when that call does not return. -/
theorem extracted_at_closure_fails (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0) (shift : Std.U32) (divisor : Std.U64) (hs : shift.val < 128)
    (hd : divisor.val ≠ 0)
    (he : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = none)
    (x : Std.U128) (hx : x.val = (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).own) :
    (∀ e, inst.call_once own_after x = Result.fail e →
      m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor = Result.fail e) ∧
    (inst.call_once own_after x = Result.div →
      m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor = Result.div) := by
  obtain ⟨x', K, hx', -, heq⟩ := hm.premium_at_any inst side gross_base gross_entry buy notional
    point backing field_bps certified own_after shift divisor hs hd he
  have hxx : x' = x := UScalar.val_eq_imp _ _ (hx'.trans hx.symm)
  subst hxx
  exact ⟨fun e hf => by rw [heq, hf, bind_fail], fun hdv => by rw [heq, hdv, bind_div]⟩

/-- On the extraction, for every closure, with no hypothesis on it: off its exempt paths and its
    early returns, `crowd_premium_quote_e6` fails with the error of its closure's call at the own
    side's base when that call fails, and does not return when that call does not return. -/
theorem extracted_closure_fails (s : m.M) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (own_after : T0)
    (hf : ¬ 10000 ≤ field_bps.val) (hs : m.secure s = false)
    (hside : ((m.side s).isSome || m.emptyLive s) = true)
    (he : (m.topIn s buy notional point backing field_bps certified).early = none)
    (x : Std.U128) (hx : x.val = (m.topIn s buy notional point backing field_bps certified).own) :
    (∀ e, inst.call_once own_after x = Result.fail e →
      m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified own_after =
        Result.fail e) ∧
    (inst.call_once own_after x = Result.div →
      m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified own_after =
        Result.div) := by
  obtain ⟨x', K, hx', -, heq⟩ := hm.premium_any inst s buy notional point backing field_bps
    certified own_after hf hs hside he
  have hxx : x' = x := UScalar.val_eq_imp _ _ (hx'.trans hx.symm)
  subst hxx
  exact ⟨fun e hf => by rw [heq, hf, bind_fail], fun hdv => by rw [heq, hdv, bind_div]⟩

/-- On the extraction, on every input where `floor(B × bps / 10,000)` is below `2^64` (every
    `bps ≤ 10,000` among them, `backingShare_le`): `backing_share` answers it; elsewhere it answers
    `backingShareAny`, the wrapped sum or an overflow panic (`Refines.backing_share_any`). -/
theorem extracted_backing_share (b : Std.U64) (bps : Std.U16)
    (h : b.val * bps.val / 10000 < 2 ^ 64) :
    ∃ r, m.backing_share b bps = ok r ∧ r.val = backingShare b.val bps.val :=
  (hm.backing_share_any b bps).1 _ (backingShareAny_eq _ _ h)

/-- On the extraction, no early return, the closure answering `v`: when the lead does not grow,
    `crowd_premium_quote_e6_at` answers `Ok (0, v)`. -/
theorem extracted_at_no_growth (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0) (shift : Std.U32) (divisor : Std.U64) (v : Std.U128)
    (hs : shift.val < 128) (hd : divisor.val ≠ 0)
    (he : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = none)
    (hc : ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).own → inst.call_once own_after x = ok (.Ok v))
    (hl : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).leadAfter v.val ≤ (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).leadBefore) :
    ∃ r, m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
      field_bps certified own_after shift divisor = ok (.Ok r) ∧ rd r = (0, v.val) :=
  Interface.Refines.spec_ok (extracted_at_after hm inst side gross_base gross_entry buy notional
    point backing field_bps certified own_after shift divisor v hs hd he hc) (after_no_growth _ hl)

/-- On the extraction, no early return, the closure answering `v`: when the lead after is worth at
    most the free lead `H`, `crowd_premium_quote_e6_at` answers `Ok (0, v)`. -/
theorem extracted_at_within_free (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0) (shift : Std.U32) (divisor : Std.U64) (v : Std.U128)
    (hs : shift.val < 128) (hd : divisor.val ≠ 0)
    (he : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = none)
    (hc : ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).own → inst.call_once own_after x = ok (.Ok v))
    (hw : pointValue ((m.atIn side gross_base gross_entry buy notional point backing field_bps
      certified shift divisor).leadAfter v.val) point.val ≤ (m.atIn side gross_base gross_entry buy
      notional point backing field_bps certified shift divisor).free) :
    ∃ r, m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
      field_bps certified own_after shift divisor = ok (.Ok r) ∧ rd r = (0, v.val) :=
  Interface.Refines.spec_ok (extracted_at_after hm inst side gross_base gross_entry buy notional
    point backing field_bps certified own_after shift divisor v hs hd he hc)
        (after_within_free _ hw)

/-- On the extraction, no early return, the closure answering `v`: every `Ok (p, b)` answer of
    `crowd_premium_quote_e6_at` has `p = floor(z1² / D) − floor(z0² / D)` and `b = v`. -/
theorem extracted_at_formula (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0) (shift : Std.U32) (divisor : Std.U64) (v : Std.U128)
    (hs : shift.val < 128) (hd : divisor.val ≠ 0)
    (he : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = none)
    (hc : ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).own → inst.call_once own_after x = ok (.Ok v))
    (r : Std.U64 × Std.U128)
    (hr : m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
      field_bps certified own_after shift divisor = ok (.Ok r)) :
    r.1.val = (m.atIn side gross_base gross_entry buy notional point backing field_bps certified
      shift divisor).cost v.val ∧ r.2 = v := by
  have h := Interface.Refines.ok_spec (extracted_at_after hm inst side gross_base gross_entry buy
    notional point backing field_bps certified own_after shift divisor v hs hd he hc) hr
  obtain ⟨h1, h2⟩ := after_ok _ h
  exact ⟨h1, UScalar.val_eq_imp _ _ h2⟩

/-- On the extraction, no early return, the closure answering `v`: `crowd_premium_quote_e6_at`
    refuses exactly when the lead and its excess grow and `z1 ≥ 2^55` or the premium is `2^64` or
    more, and then with 36 (`ExecutionBoundsExceeded`). -/
theorem extracted_at_refused (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0) (shift : Std.U32) (divisor : Std.U64) (v : Std.U128)
    (hs : shift.val < 128) (hd : divisor.val ≠ 0)
    (he : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = none)
    (hc : ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).own → inst.call_once own_after x = ok (.Ok v)) :
    let i := m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor
    (∀ e, m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor = ok (.Err e) →
      m.code e = executionBoundsExceeded ∧ i.leadBefore < i.leadAfter v.val ∧
        i.excessBefore < i.excessAfter v.val ∧
        (2 ^ 55 ≤ i.excessAfter v.val ∨ 2 ^ 64 ≤ i.cost v.val)) ∧
    (i.leadBefore < i.leadAfter v.val ∧ i.excessBefore < i.excessAfter v.val ∧
        (2 ^ 55 ≤ i.excessAfter v.val ∨ 2 ^ 64 ≤ i.cost v.val) →
      ∃ e, m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor = ok (.Err e) ∧
        m.code e = executionBoundsExceeded) := by
  intro i
  have hr := extracted_at_after hm inst side gross_base gross_entry buy notional point backing
    field_bps certified own_after shift divisor v hs hd he hc
  refine ⟨fun e hx => (after_error i).1 (Interface.Refines.err_spec hr hx), fun h => ?_⟩
  exact Interface.Refines.spec_err hr ((after_error i).2 ⟨rfl, h⟩)

/-- On the extraction, monotone in the base after: two closure values whose calls answer `v ≤ v'`
    (no early return): when both land, the first premium is at most the second; the second is
    refused, with the same error, whenever the first is. -/
theorem extracted_at_mono (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after own_after' : T0) (shift : Std.U32) (divisor : Std.U64) (v v' : Std.U128)
    (hs : shift.val < 128) (hd : divisor.val ≠ 0)
    (he : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = none)
    (hc : ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).own → inst.call_once own_after x = ok (.Ok v))
    (hc' : ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor).own → inst.call_once own_after' x = ok (.Ok v'))
    (hv : v.val ≤ v'.val) :
    (∀ r r', m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point
        backing field_bps certified own_after shift divisor = ok (.Ok r) →
      m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after' shift divisor = ok (.Ok r') → r.1.val ≤ r'.1.val) ∧
    (∀ e, m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor = ok (.Err e) →
      ∃ e', m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point
        backing field_bps certified own_after' shift divisor = ok (.Err e') ∧
            m.code e' = m.code e) := by
  have hr := extracted_at_after hm inst side gross_base gross_entry buy notional point backing
    field_bps certified own_after shift divisor v hs hd he hc
  have hr' := extracted_at_after hm inst side gross_base gross_entry buy notional point backing
    field_bps certified own_after' shift divisor v' hs hd he hc'
  refine ⟨fun r r' h1 h2 => ?_, fun e h1 => ?_⟩
  · exact after_mono _ hv (Interface.Refines.ok_spec hr h1) (Interface.Refines.ok_spec hr' h2)
  · exact Interface.Refines.spec_err hr'
      (after_error_mono _ hv (Interface.Refines.err_spec hr h1))

/-- A landed call answers as the specification: `after` of its closure's answer. -/
theorem landed_after (f : Landed m) : f.i.after f.v.val = .ok (f.p.val, f.v.val) := by
  have h := Interface.Refines.ok_spec (extracted_at_after hm f.inst f.side f.gross_base
    f.gross_entry f.buy f.notional f.point f.backing f.field_bps f.certified f.own_after f.shift
    f.divisor f.v f.hs f.hd f.early f.closure) f.answer
  have hb := (after_ok _ h).2
  rw [Landed.i, h]
  simp only [rd, hb]

/-- The landed calls' premiums summed, as `payAll` of their arguments and closures' answers. -/
theorem landed_payAll (fs : List (Landed m)) :
    payAll (fs.map (fun f => (f.i, f.v.val))) = .ok (fs.map (fun f => f.p.val)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, payAll, landed_after hm f, ih, List.sum_cons]

/-- Telescoping on the extraction: landed calls of `crowd_premium_quote_e6_at` chained at the width
    `D` (each starts at the excess the previous one ended at) pay in total at least
    `floor(z_end² / D) − floor(z_start² / D)`, the premium of one call from `z_start` to `z_end`,
    and exactly that when the excess only grows. -/
theorem extracted_fills_telescope (D z : Nat) (fs : List (Landed m))
    (hc : Chained D z (fs.map (fun f => (f.i, f.v.val)))) :
    stepCost D z (last z (ends (fs.map (fun f => (f.i, f.v.val))))) ≤
        (fs.map (fun f => f.p.val)).sum ∧
      (Rising z (ends (fs.map (fun f => (f.i, f.v.val)))) →
        (fs.map (fun f => f.p.val)).sum =
          stepCost D z (last z (ends (fs.map (fun f => (f.i, f.v.val)))))) :=
  fills_telescope D z _ _ hc (landed_payAll hm fs)

end Carried

end Headline.CrowdPremium
