import ColadaEngine.Spec.Secure
/-!
  Proofs about the secure reference specification (`ColadaEngine/Spec/Secure.lean`).
-/

namespace ColadaEngine.Secure

/-- A frozen step never moves the reference or its timestamps. -/
theorem referenceStepAt_frozen (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int) :
    referenceStepAt rate r p slot unix .frozen = r := by
  simp [referenceStepAt]

/-- The allowed movement of one step is at most 1 % of the reference, whatever the elapsed time. -/
theorem delta_cap (ref num : Nat) (h : num ≤ STEP_CAP_BPS * HOUR_MS) :
    ref * num / (10000 * HOUR_MS) * 100 ≤ ref := by
  have : ref * num ≤ ref * (STEP_CAP_BPS * HOUR_MS) := Nat.mul_le_mul_left ref h
  simp only [STEP_CAP_BPS, HOUR_MS] at *
  omega

/-- The bounds a step's result satisfies, for each of its three outcomes. -/
def StepOk (ref pq x : Nat) : Prop :=
  x * 100 ≤ ref * 101 ∧ ref * 99 ≤ x * 100 ∧ min ref pq ≤ x ∧ x ≤ max ref pq ∧ x ≤ P_MAX_Q32

/-- Each of the three outcomes of a step (keep, jump to the price, clamp toward it) satisfies `StepOk`. -/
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

/-- One reference step (math.rs:554), for every rate, elapsed time, mode and oracle price: the
    reference moves by at most 1 % of itself, only toward the oracle price and never past it, stays
    at most `P_MAX_Q32`, and its slot and unix time never go backwards. No print can drag the
    breaker reference further than 1 % per step. Hypotheses: `r.refQ32 ≤ P_MAX_Q32` (every reference
    this function writes satisfies it, and above it the Rust `clamp` would panic) and `p` is a `u64`. -/
theorem referenceStepAt_props (rate : Nat) (r : Reference) (p slot : Nat) (unix : Int)
    (mode : StepMode) (hr : r.refQ32 ≤ P_MAX_Q32) (hp : p ≤ 2 ^ 64 - 1) :
    StepOk r.refQ32 (p * 2 ^ 32) (referenceStepAt rate r p slot unix mode).refQ32 ∧
    r.slot ≤ (referenceStepAt rate r p slot unix mode).slot ∧
    r.unix ≤ (referenceStepAt rate r p slot unix mode).unix ∧
    (referenceStepAt rate r p slot unix mode).lifted = r.lifted := by
  have hP : P_MAX_Q32 = (2 ^ 64 - 1) * 2 ^ 32 := rfl
  have hpq : p * 2 ^ 32 ≤ P_MAX_Q32 := by omega
  unfold referenceStepAt
  by_cases hf : mode = .frozen
  · simp only [hf, ite_true]
    exact ⟨(stepOk_cases r.refQ32 0 _ (by omega) hr hpq).1, Nat.le_refl _, Int.le_refl _, trivial⟩
  · simp only [hf, ite_false]
    generalize hnum : min (rate * min ((max (max I64_MIN (min I64_MAX (unix - r.unix))) 0).toNat * 1000)
      ((slot - r.slot) * SLOT_MS)) (STEP_CAP_BPS * HOUR_MS) = num
    have hn : num ≤ STEP_CAP_BPS * HOUR_MS := by rw [← hnum]; exact Nat.min_le_right ..
    have dc := delta_cap r.refQ32 num hn
    generalize r.refQ32 * num / (10000 * HOUR_MS) = d at dc ⊢
    have c := stepOk_cases r.refQ32 d (p * 2 ^ 32) dc hr hpq
    have m1 : r.slot ≤ max r.slot slot := Nat.le_max_left ..
    have m2 : r.unix ≤ max r.unix unix := Int.le_max_left ..
    split
    · rename_i h; exact ⟨c.2.1 h.1 h.2, m1, m2, rfl⟩
    · split
      · exact ⟨c.1, Nat.le_refl _, Int.le_refl _, rfl⟩
      · exact ⟨c.2.2, m1, m2, rfl⟩

/-- `secure_fill` and `checked_secure_fill` agree whenever the checked one succeeds (settles the
    equality half of `secure_fill_checked_directional_rounding_bounds` for every value). -/
theorem fill_eq_checked (x p refQ32 : Nat) (buy : Bool) (v : Nat)
    (h : checkedFill x p refQ32 buy = .ok v) : fill x p refQ32 buy = v := by
  unfold checkedFill at h; unfold fill
  cases buy <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;>
    (repeat' split at h) <;> (try cases h) <;> (repeat' split) <;> first | rfl | omega

end ColadaEngine.Secure
