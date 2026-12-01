/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FundingAccrualM
public import Props.FundingM

/-!
# Properties of the funding accrual specification `Spec/FundingAccrualM.lean`

Properties of the funding accrual specification `Spec/FundingAccrualM.lean`: what a returned
candidate is, that the accrual conserves funding (`index · 9000 + remainder` moves by exactly
the rate times the elapsed slots), the direction and size of that move, when the revision moves,
and the refusals. Integers, no extracted code, from the funding properties of `Props/FundingM.lean`.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.FundingAccrualM` gives it.

Proven on the specification only; `Headline.FundingAccrual` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.FundingAccrualM
open RealSpec.SolvencyCheck (INVALID_DATA)
open RealSpec.ValidateLive (validateLive)
open ColadaEngineM.Funding

variable {B : Type} {enc : Except Nat B} {s : Sol} {premium : Int} {target : Nat} {c : Cand}

/-- The index step sets `changed` exactly when slots elapse. -/
theorem indexStep_changed {index carry : Int} {last k : Nat} {rate : Int} {st : IndexStep}
    (h : indexStep index carry last k rate = .ok st) : st.changed = decide (k ≠ 0) := by
  by_cases hk : k = 0
  · subst hk; rw [indexStep_zero] at h; cases h; rfl
  · rw [indexStep_closed _ _ _ _ _ hk] at h
    split at h
    · cases h; simp [hk]
    · cases h

/-- A returned candidate: the live check passed, the last accrual slot is not 0, the remainder is
    in its range and the target is not before the last accrual slot; the candidate is the funding
    index step from the account's index and remainder over the slots to the target, at the
    closed-form rate of the premium, with a remainder in its range; the revision grows by 1 when
    the step changed the state. -/
theorem accrual_ok (hp : I64_MIN ≤ premium ∧ premium ≤ I64_MAX)
    (h : accrual enc s premium target = .ok c) :
    (∃ v, validateLive enc s.live s.obs = .ok v) ∧ s.last ≠ 0 ∧ inRange s.remainder = true ∧
      s.last ≤ target ∧
      ∃ st, indexStep s.index s.remainder s.last (target - s.last) (rateClosed premium) = .ok st ∧
        inRange st.carry = true ∧ c.index = st.index ∧ c.last = st.lastSlot ∧
        c.remainder = st.carry ∧ c.changed = st.changed ∧
        c.revision = s.revision + (if st.changed then 1 else 0) := by
  unfold accrual at h
  cases hv : validateLive enc s.live s.obs with
  | error k => rw [hv] at h; cases h
  | ok v =>
    rw [hv] at h
    dsimp only at h
    by_cases hc : s.last = 0 ∨ inRange s.remainder = false ∨ target < s.last
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc, fundingRate_closed premium hp] at h
      dsimp only at h
      have h0 : s.last ≠ 0 := fun e => hc (Or.inl e)
      have h1 : inRange s.remainder = true := by
        cases e : inRange s.remainder
        · exact absurd (Or.inr (Or.inl e)) hc
        · rfl
      have h2 : s.last ≤ target := by
        have : ¬ target < s.last := fun e => hc (Or.inr (Or.inr e))
        omega
      cases hs : indexStep s.index s.remainder s.last (target - s.last) (rateClosed premium) with
      | error e => rw [hs] at h; cases h
      | ok st =>
        rw [hs] at h
        dsimp only at h
        by_cases hr : inRange st.carry = false
        · rw [ite_eq_left hr] at h; cases h
        · rw [ite_eq_right hr] at h
          have hr' : inRange st.carry = true := by simpa using hr
          refine ⟨⟨v, rfl⟩, h0, h1, h2, st, rfl, hr', ?_⟩
          by_cases hch : st.changed = true
          · rw [ite_eq_left hch] at h
            by_cases hrev : s.revision + 1 < 2 ^ 64
            · rw [ite_eq_left hrev] at h; cases h
              exact ⟨rfl, rfl, rfl, hch.symm, by rw [hch]; rfl⟩
            · rw [ite_eq_right hrev] at h; cases h
          · rw [ite_eq_right hch] at h; cases h
            have hf : st.changed = false := by simpa using hch
            exact ⟨rfl, rfl, rfl, hf.symm, by rw [hf]; rfl⟩

/-- The accrual conserves funding: `index · 9000 + remainder` grows by exactly the closed-form rate
    of the premium times the slots from the last accrual slot to the target; the last accrual slot
    becomes the target, and the remainder stays between -8999 and 8999. -/
theorem accrual_conserves (hp : I64_MIN ≤ premium ∧ premium ≤ I64_MAX)
    (h : accrual enc s premium target = .ok c) :
    c.index * 9000 + c.remainder =
        s.index * 9000 + s.remainder + rateClosed premium * ((target - s.last : Nat) : Int) ∧
      c.last = target ∧ -8999 ≤ c.remainder ∧ c.remainder ≤ 8999 := by
  obtain ⟨-, -, hr, hl, st, hs, hcr, e1, e2, e3, -, -⟩ := accrual_ok hp h
  simp only [inRange, decide_eq_true_eq] at hr hcr
  obtain ⟨i1, -, -, -, i5, -, -⟩ := indexStep_invariant _ _ _ _ _ st ⟨by omega, by omega⟩ hs
  rw [e1, e2, e3]
  exact ⟨i1, by omega, hcr.1, hcr.2⟩

/-- The funding an accrual moves has the sign of the premium, is 0 inside the 0.05 % deadband,
    and is at most the rate cap times the elapsed slots in absolute value. -/
theorem accrual_follows_premium (hp : I64_MIN ≤ premium ∧ premium ≤ I64_MAX)
    (h : accrual enc s premium target = .ok c) :
    (0 ≤ premium → s.index * 9000 + s.remainder ≤ c.index * 9000 + c.remainder) ∧
      (premium ≤ 0 → c.index * 9000 + c.remainder ≤ s.index * 9000 + s.remainder) ∧
      (premium.natAbs < 2147480 → c.index * 9000 + c.remainder = s.index * 9000 + s.remainder) ∧
      c.index * 9000 + c.remainder ≤
        s.index * 9000 + s.remainder + RATE_CAP * ((target - s.last : Nat) : Int) ∧
      s.index * 9000 + s.remainder - RATE_CAP * ((target - s.last : Nat) : Int) ≤
        c.index * 9000 + c.remainder := by
  obtain ⟨i1, -, -, -⟩ := accrual_conserves hp h
  rw [i1]
  have hk : (0 : Int) ≤ ((target - s.last : Nat) : Int) := Int.natCast_nonneg _
  have hb := rateClosed_bounds premium
  have hsg := rateClosed_sign premium
  have u1 := Int.mul_le_mul_of_nonneg_right hb.2 hk
  have u2 := Int.mul_le_mul_of_nonneg_right hb.1 hk
  rw [Int.neg_mul] at u2
  refine ⟨fun p0 => ?_, fun p0 => ?_, fun pd => ?_, by omega, by omega⟩
  · have : 0 ≤ rateClosed premium := by
      have := hsg.2; omega
    have := Int.mul_nonneg this hk; omega
  · have : 0 ≤ -rateClosed premium := by
      have := hsg.1; omega
    have := Int.mul_nonneg this hk; rw [Int.neg_mul] at this; omega
  · rw [rateClosed_deadband premium pd, Int.zero_mul]; omega

/-- The accrual changes the funding state exactly when the target is after the last accrual
    slot, and the revision grows by 1 exactly then. -/
theorem accrual_changed (hp : I64_MIN ≤ premium ∧ premium ≤ I64_MAX)
    (h : accrual enc s premium target = .ok c) :
    c.changed = decide (s.last < target) ∧
      c.revision = s.revision + (if s.last < target then 1 else 0) := by
  obtain ⟨-, -, -, hl, st, hs, -, -, -, -, e4, e5⟩ := accrual_ok hp h
  have hc := indexStep_changed hs
  have hd : decide (target - s.last ≠ 0) = decide (s.last < target) := by
    by_cases ht : s.last < target
    · rw [decide_eq_true ht, decide_eq_true (by omega : target - s.last ≠ 0)]
    · rw [decide_eq_false ht, decide_eq_false (by omega : ¬ target - s.last ≠ 0)]
  rw [hd] at hc
  rw [e4, e5, hc]
  by_cases ht : s.last < target
  · simp [ht]
  · simp [ht]

/-- At the last accrual slot the accrual keeps the funding state and the revision. -/
theorem accrual_same_slot (hp : I64_MIN ≤ premium ∧ premium ≤ I64_MAX)
    (h : accrual enc s premium s.last = .ok c) :
    c.index = s.index ∧ c.remainder = s.remainder ∧ c.last = s.last ∧ c.changed = false ∧
      c.revision = s.revision := by
  obtain ⟨-, -, -, -, st, hs, -, e1, e2, e3, e4, e5⟩ := accrual_ok hp h
  rw [Nat.sub_self, indexStep_zero] at hs
  cases hs
  exact ⟨e1, e3, e2, e4, by rw [e5]; rfl⟩

/-- An account the live check refuses is refused with the code of the live check. -/
theorem accrual_refuses_live {k : Nat} (hv : validateLive enc s.live s.obs = .error k) :
    accrual enc s premium target = .error k := by
  unfold accrual; rw [hv]

/-- An account the live check accepts, with a last accrual slot of 0, a remainder out of its
    range or a target before the last accrual slot, is refused with `InvalidAccountData`. -/
theorem accrual_refuses_state {v : B} (hv : validateLive enc s.live s.obs = .ok v)
    (hc : s.last = 0 ∨ inRange s.remainder = false ∨ target < s.last) :
    accrual enc s premium target = .error INVALID_DATA := by
  unfold accrual; rw [hv]; dsimp only; exact ite_eq_left hc

end RealSpec.FundingAccrualM
