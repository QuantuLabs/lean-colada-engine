/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the secure reference step and the open breaker at 006d4f53

Hand specification of the secure reference step and the open breaker of the program candidate
006d4f53 (`006d4f53` of the Colada program repository, programs/engine/src/secure.rs:31-71 and
:114-122), as a Lean `module`. The constants, `StepMode`, `Reference`, `clampNat` and the breaker
are those of `ColadaEngine/Spec/Secure.lean`; the step is `referenceStepAt` except that a
step whose allowed movement `delta` is zero keeps the reference, its slot and its unix time,
whatever the price and the mode. Integers, no extracted code.

A hand-written model: `Interface.SecureStep` states the equality of the extracted functions with it.
-/

@[expose] public section
namespace RealSpec.SecureCandidateM

/-- `SECURE_RATE_BPS_PER_HOUR`: the reference follows the price at 2 % per hour. -/
def RATE_BPS_PER_HOUR : Nat := 200
/-- `SECURE_STEP_CAP_BPS`: at most 1 % per step. -/
def STEP_CAP_BPS : Nat := 100
/-- `SECURE_SLOT_MS`. -/
def SLOT_MS : Nat := 400
/-- `SECURE_BREAKER_BPS`: opens refused beyond 5 % from the reference. -/
def BREAKER_BPS : Nat := 500
/-- `SECURE_BREAKER_BOTH_SIDES`. -/
def BREAKER_BOTH_SIDES : Bool := true
/-- `HOUR_MS`. -/
def HOUR_MS : Nat := 3600000
/-- `SECURE_P_MAX_Q32`: the largest `u64` price in Q32. -/
def P_MAX_Q32 : Nat := (2 ^ 64 - 1) * 2 ^ 32

/-- `i64::MIN`, the smallest value of a Rust `i64`. -/
def I64_MIN : Int := -2 ^ 63
/-- `i64::MAX`, the largest value of a Rust `i64`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- `SecureStepMode`. -/
inductive StepMode where
  | fresh
  | open
  | frozen
  deriving DecidableEq, Repr

/-- `SecureReferenceVNext`: the reference price in Q32 and the slot and unix time it was last
    moved at. -/
structure Reference where
  lifted : Bool
  refQ32 : Nat
  slot : Nat
  unix : Int
  deriving DecidableEq, Repr

/-- Rust's `Ord::clamp` on `u128`. -/
def clampNat (x lo hi : Nat) : Nat :=
  if x < lo then lo else if hi < x then hi else x

/-- secure.rs:41 `secure_reference_step_at` at 006d4f53. -/
def candidateStepAt (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode) :
    Reference :=
  if mode = .frozen then r else
    let du := (max (max I64_MIN (min I64_MAX (unix - r.unix))) 0).toNat * 1000
    let ds := (slot - r.slot) * SLOT_MS
    let num := min (rate * min du ds) (STEP_CAP_BPS * HOUR_MS)
    let delta := r.refQ32 * num / (10000 * HOUR_MS)
    let lo := r.refQ32 - delta
    let hi := min (r.refQ32 + delta) P_MAX_Q32
    let pq := p * 2 ^ 32
    let moveTo := fun (x : Nat) => (⟨r.lifted, x, max r.slot slot, max r.unix unix⟩ : Reference)
    if delta = 0 then r
    else if lo ≤ pq ∧ pq ≤ hi then moveTo pq
    else moveTo (clampNat pq lo hi)

/-- secure.rs:31 `secure_reference_step` at 006d4f53: the step at 2 % per hour. -/
def candidateStep (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode) : Reference :=
  candidateStepAt RATE_BPS_PER_HOUR r p slot unix mode

/-- secure.rs:118 `secure_breaker_allows_open_sides`: an open is allowed when the oracle price is
    within 5 % of the reference, or (in one-sided mode) when it moves away from the reference in
    the trader's disfavour. -/
def breakerAllowsOpenSides (p refQ32 : Nat) (buy bothSides : Bool) : Bool :=
  let pq := p * 2 ^ 32
  let diff := if pq ≤ refQ32 then refQ32 - pq else pq - refQ32
  decide (diff * 10000 ≤ BREAKER_BPS * refQ32) ||
    (!bothSides && !(if buy then decide (pq < refQ32) else decide (refQ32 < pq)))

/-- secure.rs:114 `secure_breaker_allows_open`: both sides guarded. -/
def breakerAllowsOpen (p refQ32 : Nat) (buy : Bool) : Bool :=
  breakerAllowsOpenSides p refQ32 buy BREAKER_BOTH_SIDES

/-- The bounds a step's result satisfies. -/
def StepOk (ref pq x : Nat) : Prop :=
  x * 100 ≤ ref * 101 ∧ ref * 99 ≤ x * 100 ∧ min ref pq ≤ x ∧ x ≤ max ref pq ∧ x ≤ P_MAX_Q32

/-- A frozen step never moves the reference or its timestamps. -/
theorem candidateStepAt_frozen (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) :
    candidateStepAt rate r p slot unix .frozen = r := by
  simp [candidateStepAt]

/-- The allowed movement of one step is at most 1 % of the reference, whatever the elapsed time. -/
theorem delta_cap (ref num : Nat) (h : num ≤ STEP_CAP_BPS * HOUR_MS) :
    ref * num / (10000 * HOUR_MS) * 100 ≤ ref := by
  have : ref * num ≤ ref * (STEP_CAP_BPS * HOUR_MS) := Nat.mul_le_mul_left ref h
  simp only [STEP_CAP_BPS, HOUR_MS] at *
  omega

/-- Each of the three outcomes of a step (keep, jump to the price, clamp toward it) satisfies
    `StepOk`. -/
theorem stepOk_cases (ref d pq : Nat) (hd : d * 100 ≤ ref) (hr : ref ≤ P_MAX_Q32)
    (hp : pq ≤ P_MAX_Q32) :
    StepOk ref pq ref ∧ (ref - d ≤ pq → pq ≤ min (ref + d) P_MAX_Q32 → StepOk ref pq pq) ∧
      StepOk ref pq (clampNat pq (ref - d) (min (ref + d) P_MAX_Q32)) := by
  unfold StepOk clampNat
  simp only [Nat.min_def, Nat.max_def]
  refine ⟨?_, ?_, ?_⟩
  · repeat' split
    all_goals omega
  · intro h1 h2
    revert h2
    repeat' split
    all_goals omega
  · repeat' split
    all_goals omega

/-- One reference step of 006d4f53, for every rate, elapsed time, mode and oracle price: the
    reference moves toward the oracle price, by at most 1 % of itself and never past it, stays at
    most `P_MAX_Q32`, and its slot and unix time never go backwards. Hypotheses:
    `r.refQ32 ≤ P_MAX_Q32` and `p` is a `u64`. -/
theorem candidateStepAt_props (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int)
    (mode : StepMode) (hr : r.refQ32 ≤ P_MAX_Q32) (hp : p ≤ 2 ^ 64 - 1) :
    StepOk r.refQ32 (p * 2 ^ 32) (candidateStepAt rate r p slot unix mode).refQ32 ∧
    r.slot ≤ (candidateStepAt rate r p slot unix mode).slot ∧
    r.unix ≤ (candidateStepAt rate r p slot unix mode).unix ∧
    (candidateStepAt rate r p slot unix mode).lifted = r.lifted := by
  have hP : P_MAX_Q32 = (2 ^ 64 - 1) * 2 ^ 32 := rfl
  have hpq : p * 2 ^ 32 ≤ P_MAX_Q32 := by omega
  unfold candidateStepAt
  by_cases hf : mode = .frozen
  · simp only [hf, ite_true]
    exact ⟨(stepOk_cases r.refQ32 0 _ (by omega) hr hpq).1, Nat.le_refl _, Int.le_refl _, trivial⟩
  · simp only [hf, ite_false]
    generalize hnum : min (rate * min ((max (max I64_MIN
        (min I64_MAX (unix - r.unix))) 0).toNat * 1000)
      ((slot - r.slot) * SLOT_MS)) (STEP_CAP_BPS * HOUR_MS) = num
    have hn : num ≤ STEP_CAP_BPS * HOUR_MS := by rw [← hnum]; exact Nat.min_le_right ..
    have dc := delta_cap r.refQ32 num hn
    generalize r.refQ32 * num / (10000 * HOUR_MS) = d at dc ⊢
    have c := stepOk_cases r.refQ32 d (p * 2 ^ 32) dc hr hpq
    have m1 : r.slot ≤ max r.slot slot := Nat.le_max_left ..
    have m2 : r.unix ≤ max r.unix unix := Int.le_max_left ..
    split
    · exact ⟨c.1, Nat.le_refl _, Int.le_refl _, rfl⟩
    · split
      · rename_i h; exact ⟨c.2.1 h.1 h.2, m1, m2, rfl⟩
      · exact ⟨c.2.2, m1, m2, rfl⟩

end RealSpec.SecureCandidateM
