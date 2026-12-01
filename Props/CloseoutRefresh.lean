/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CloseoutRefreshM

/-!
# Properties of the closeout capacity refresh specification `Spec/CloseoutRefreshM.lean`

Properties of the closeout capacity refresh specification `Spec/CloseoutRefreshM.lean`: what an
answer has checked, the certificate a fresh answer writes, and the refusals. Integers, no
extracted code.

Rust source: `accounting/liquidation.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.CloseoutRefreshM` gives it.

Proven on the specification only; `Headline.CloseoutRefresh` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.CloseoutRefreshM
open RealSpec.CloseoutCap (narrow U64_MAX narrow_le narrow_eq_min)

variable {quote : Except Nat Nat} {i : In} {o : Out}

/-- Passed checks: both revisions are the ones expected, the accounts are linked, the solvency
    account is live and its last observation hash is not 32 zero bytes. -/
theorem checks_ok (h : checks i = .ok ()) :
    i.marginRevision = i.expectedMargin ∧ i.solvencyRevision = i.expectedSolvency ∧
      i.linked = true ∧ i.live = true ∧ i.obsZero = false := by
  unfold checks at h
  by_cases h1 : i.marginRevision ≠ i.expectedMargin
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : i.solvencyRevision ≠ i.expectedSolvency
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : i.linked = false ∨ i.live = false ∨ i.obsZero = true
  · rw [ite_eq_left h3] at h; cases h
  simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at h3
  exact ⟨by omega, by omega, h3.1, h3.2.1, h3.2.2⟩

/-- A revision that is not the one expected is refused with `StateVersionMismatch`. -/
theorem checks_revision
    (h : i.marginRevision ≠ i.expectedMargin ∨ i.solvencyRevision ≠ i.expectedSolvency) :
    checks i = .error STATE_VERSION_MISMATCH := by
  unfold checks
  by_cases h1 : i.marginRevision ≠ i.expectedMargin
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_left (h.resolve_left h1)]

/-- With both revisions the ones expected, accounts not linked, a solvency account that is not
    live or a last observation hash of 32 zero bytes are refused with
    `OperationSequenceMismatch`. -/
theorem checks_link (h1 : i.marginRevision = i.expectedMargin)
    (h2 : i.solvencyRevision = i.expectedSolvency)
    (h : i.linked = false ∨ i.live = false ∨ i.obsZero = true) :
    checks i = .error SEQUENCE := by
  unfold checks
  rw [ite_eq_right (show ¬ (i.marginRevision ≠ i.expectedMargin) from not_not_intro h1),
    ite_eq_right (show ¬ (i.solvencyRevision ≠ i.expectedSolvency) from not_not_intro h2),
    ite_eq_left h]

/-- The refusal of the checks is the refresh's. -/
theorem refresh_refuses {c : Nat} (h : checks i = .error c) : refresh quote i = .error c := by
  unfold refresh; rw [h]

/-- An answer of the refresh: the checks passed and the conversion returned a value `w`; the
    answer is the account unchanged when its certificate already says what a fresh one would, else
    a fresh certificate, ready when there is no bad debt, absorbing the narrowed value less the bad
    debt, at a next solvency revision below `2^64`. -/
theorem refresh_ok (h : refresh quote i = .ok o) :
    checks i = .ok () ∧ ∃ w, quote = .ok w ∧
      ((o = .same ∧ current i (narrow w - i.badDebt) = true) ∨
        (o = .fresh (decide (i.badDebt = 0)) (narrow w - i.badDebt) ∧
          current i (narrow w - i.badDebt) = false ∧ i.solvencyRevision + 1 < 2 ^ 64)) := by
  unfold refresh at h
  cases hc : checks i with
  | error c => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h; dsimp only at h
    cases quote with
    | error c => dsimp only at h; cases h
    | ok w =>
      dsimp only at h
      refine ⟨by first | rfl | exact hc, w, rfl, ?_⟩
      by_cases hcur : current i (narrow w - i.badDebt) = true
      · rw [ite_eq_left hcur] at h; cases h; exact Or.inl ⟨rfl, hcur⟩
      rw [ite_eq_right hcur] at h
      by_cases hr : 2 ^ 64 ≤ i.solvencyRevision + 1
      · rw [ite_eq_left hr] at h; cases h
      rw [ite_eq_right hr] at h
      cases h
      exact Or.inr ⟨rfl, by simpa using hcur, Nat.lt_of_not_le hr⟩

/-- A fresh certificate: it absorbs the smaller of the conversion value and `u64::MAX`, less the
    bad debt, floored at 0, so never more than the conversion value nor more than `u64::MAX` less
    the bad debt; it is ready exactly when there is no bad debt; and the next solvency revision is
    below `2^64`. -/
theorem refresh_fresh {r : Bool} {mx : Nat} (h : refresh quote i = .ok (.fresh r mx)) :
    ∃ w, quote = .ok w ∧ mx = min w U64_MAX - i.badDebt ∧ r = decide (i.badDebt = 0) ∧
      mx ≤ w ∧ mx ≤ U64_MAX - i.badDebt ∧ i.solvencyRevision + 1 < 2 ^ 64 := by
  obtain ⟨-, w, hq, hs | ⟨hf, -, hr⟩⟩ := refresh_ok h
  · cases hs.1
  · cases hf
    have h1 := Nat.min_le_left w U64_MAX
    have h2 := Nat.min_le_right w U64_MAX
    rw [narrow_eq_min]
    exact ⟨w, hq, rfl, rfl, by omega, by omega, hr⟩

/-- The account is returned unchanged exactly when its certificate already says what a fresh one
    would. -/
theorem refresh_same (h : refresh quote i = .ok .same) :
    ∃ w, quote = .ok w ∧ current i (narrow w - i.badDebt) = true := by
  obtain ⟨-, w, hq, hs | ⟨hf, -, -⟩⟩ := refresh_ok h
  · exact ⟨w, hq, hs.2⟩
  · cases hf

/-- The fields the refresh reads on its fresh candidate `r`, `mx`, at the revisions it expects
    next: the next solvency revision, and the certificate it wrote. -/
def next (i : In) (r : Bool) (mx : Nat) : In :=
  { i with solvencyRevision := i.solvencyRevision + 1,
           expectedSolvency := i.solvencyRevision + 1,
           cert := some ⟨r, mx, i.marginRevision, i.solvencyRevision, true, i.obsSlot⟩ }

/-- A second refresh of a fresh answer, at the next solvency revision and with the same
    conversion answer, returns the account unchanged. -/
theorem refresh_settles {r : Bool} {mx : Nat} (h : refresh quote i = .ok (.fresh r mx)) :
    refresh quote (next i r mx) = .ok .same := by
  obtain ⟨hc, w, hq, hs | ⟨hf, -, -⟩⟩ := refresh_ok h
  · cases hs.1
  · cases hf
    obtain ⟨h1, -, h3, h4, h5⟩ := checks_ok hc
    subst hq
    have hc' : checks (next i (decide (i.badDebt = 0)) (narrow w - i.badDebt)) = .ok () := by
      simp [checks, next, h1, h3, h4, h5]
    have hcur : current (next i (decide (i.badDebt = 0)) (narrow w - i.badDebt))
        (narrow w - (next i (decide (i.badDebt = 0)) (narrow w - i.badDebt)).badDebt) = true := by
      simp [current, next]
      all_goals rfl
    unfold refresh
    rw [hc']
    dsimp only
    rw [ite_eq_left hcur]

end RealSpec.CloseoutRefreshM
