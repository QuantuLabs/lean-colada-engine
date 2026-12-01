/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FreezeCoreM

/-!
# Properties of the specification of `candidate_freeze_terminal_coverage_core_vnext`

Properties of the specification of `candidate_freeze_terminal_coverage_core_vnext`
(`Spec/FreezeCoreM.lean`): the refusals of the checks, what a returned freeze computes, and what
its coverage says: at most `2^64`, the asset over the total in Q64 rounded down, `2^64` exactly
when the asset is the whole total, and with a funded loss the whole total.

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.FreezeCoreM` gives it.

Proven on the specification only; `Headline.FreezeCore` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.FreezeCoreM
open RealSpec.CloseoutCap (narrow)

/-- A refusal of the checks is the freeze's, whatever the conversion answers. -/
theorem freeze_refuses {i : In} {k : Nat} (q : Except Nat Nat) (h : checks i = .error k) :
    freeze q i = .error k := by
  unfold freeze; rw [h]

/-- Accounts that are not linked are refused with `CollateralProfileMismatch`. -/
theorem checks_link {i : In} (h : i.linked = false) : checks i = .error PROFILE := by
  unfold checks; rw [if_pos h]

/-- Linked accounts that fail one of the seventeen tests are refused with
    `OperationSequenceMismatch`. -/
theorem checks_ready {i : In} (hl : i.linked = true) (h : ready i = false) :
    checks i = .error SEQUENCE := by
  unfold checks; rw [if_neg (by simp [hl]), if_pos h]

/-- The checks pass on linked accounts that pass the seventeen tests. -/
theorem checks_pass {i : In} (hl : i.linked = true) (h : ready i = true) : checks i = .ok () := by
  unfold checks
  rw [if_neg (by simp [hl]), if_neg (by simp [h])]

/-- Checks that pass mean linked accounts that pass the seventeen tests. -/
theorem checks_ok {i : In} (h : checks i = .ok ()) : i.linked = true ∧ ready i = true := by
  unfold checks at h
  by_cases hl : i.linked = false
  · rw [if_pos hl] at h; cases h
  · rw [if_neg hl] at h
    by_cases hr : ready i = false
    · rw [if_pos hr] at h; cases h
    · exact ⟨by simpa using hl, by simpa using hr⟩

/-- A returned freeze: the checks passed, the conversion returned `w`, the asset is `w` narrowed
    and capped at the total, the coverage is that of the asset over the total, `2^64` with a
    funded loss, and the nonce and the revision grow by 1, below `2^64`. -/
theorem freeze_ok {q : Except Nat Nat} {i : In} {o : Out} (h : freeze q i = .ok o) :
    checks i = .ok () ∧ ∃ w, q = .ok w ∧ o.asset = min (narrow w) i.total ∧
      o.coverage = coverage o.asset i.total ∧ (i.fundedLoss = true → o.coverage = 2 ^ 64) ∧
      o.nonce = i.nonce + 1 ∧ o.nonce < 2 ^ 64 ∧ o.revision = i.revision + 1 ∧
      o.revision < 2 ^ 64 := by
  unfold freeze at h
  cases hc : checks i with
  | error c => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    cases u
    cases q with
    | error c => dsimp only at h; cases h
    | ok w =>
      dsimp only at h
      by_cases h1 : i.fundedLoss = true ∧ coverage (min (narrow w) i.total) i.total ≠ 2 ^ 64
      · rw [if_pos h1] at h; cases h
      rw [if_neg h1] at h
      by_cases h2 : 2 ^ 64 ≤ i.nonce + 1
      · rw [if_pos h2] at h; cases h
      rw [if_neg h2] at h
      by_cases h3 : 2 ^ 64 ≤ i.revision + 1
      · rw [if_pos h3] at h; cases h
      rw [if_neg h3] at h
      cases h
      refine ⟨rfl, w, rfl, rfl, rfl, fun hf => ?_, rfl, by show i.nonce + 1 < 2 ^ 64; omega, rfl,
        by show i.revision + 1 < 2 ^ 64; omega⟩
      exact Classical.byContradiction fun hne => h1 ⟨hf, hne⟩

/-- The coverage of a total of 0 is `2^64`. -/
theorem coverage_zero (a : Nat) : coverage a 0 = 2 ^ 64 := by
  unfold coverage; rw [if_pos rfl]

/-- The coverage of an asset at most the total is at most `2^64`. -/
theorem coverage_le {a t : Nat} (h : a ≤ t) : coverage a t ≤ 2 ^ 64 := by
  unfold coverage
  by_cases ht : t = 0
  · rw [if_pos ht]; exact Nat.le_refl _
  · rw [if_neg ht]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

/-- The coverage of a nonzero total is the asset over the total in Q64, rounded down. -/
theorem coverage_floor {a t : Nat} (ht : t ≠ 0) :
    coverage a t * t ≤ a * 2 ^ 64 ∧ a * 2 ^ 64 < (coverage a t + 1) * t := by
  unfold coverage
  rw [if_neg ht]
  have h1 := Nat.div_add_mod (a * 2 ^ 64) t
  have h2 := Nat.mod_lt (a * 2 ^ 64) (Nat.pos_of_ne_zero ht)
  rw [Nat.mul_comm t] at h1
  rw [Nat.add_mul, Nat.one_mul]
  generalize a * 2 ^ 64 / t * t = P at h1 ⊢
  generalize a * 2 ^ 64 % t = r at h1 h2
  generalize a * 2 ^ 64 = A at h1 ⊢
  omega

/-- For a nonzero total and an asset at most the total, the coverage is `2^64` exactly when the
    asset is the total. -/
theorem coverage_full {a t : Nat} (ht : t ≠ 0) (hle : a ≤ t) : coverage a t = 2 ^ 64 ↔ a = t := by
  constructor
  · intro h
    have f1 := (coverage_floor (a := a) ht).1
    rw [h, Nat.mul_comm (2 ^ 64) t] at f1
    have := Nat.le_of_mul_le_mul_right f1 (Nat.two_pow_pos 64)
    omega
  · intro h
    subst h
    unfold coverage
    rw [if_neg ht]
    exact Nat.mul_div_cancel_left (2 ^ 64) (Nat.pos_of_ne_zero ht)

/-- What a returned freeze covers: the asset is at most the total; its coverage is at most
    `2^64`, `2^64` for a total of 0, and otherwise the asset over the total in Q64 rounded down;
    for a nonzero total the coverage is `2^64` exactly when the asset is the total; and with a
    funded loss the asset is the whole total and the coverage `2^64`. -/
theorem freeze_covers {q : Except Nat Nat} {i : In} {o : Out} (h : freeze q i = .ok o) :
    o.asset ≤ i.total ∧ o.coverage ≤ 2 ^ 64 ∧ (i.total = 0 → o.coverage = 2 ^ 64) ∧
    (i.total ≠ 0 → o.coverage * i.total ≤ o.asset * 2 ^ 64 ∧
      o.asset * 2 ^ 64 < (o.coverage + 1) * i.total) ∧
    (i.total ≠ 0 → (o.coverage = 2 ^ 64 ↔ o.asset = i.total)) ∧
    (i.fundedLoss = true → o.asset = i.total ∧ o.coverage = 2 ^ 64) := by
  obtain ⟨-, w, -, ha, hcv, hf, -⟩ := freeze_ok h
  have hle : o.asset ≤ i.total := by rw [ha]; exact Nat.min_le_right _ _
  refine ⟨hle, by rw [hcv]; exact coverage_le hle, fun ht => by rw [hcv, ht, coverage_zero],
    fun ht => by rw [hcv]; exact coverage_floor ht,
        fun ht => by rw [hcv]; exact coverage_full ht hle,
    fun hfl => ⟨?_, hf hfl⟩⟩
  by_cases ht : i.total = 0
  · rw [ht] at hle ⊢; omega
  · exact (coverage_full ht hle).1 (by rw [← hcv]; exact hf hfl)

end RealSpec.FreezeCoreM
