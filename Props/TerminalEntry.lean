/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.TerminalEntryM

/-!
# Properties of the terminal entry specification `Spec/TerminalEntryM.lean`

Properties of the terminal entry specification `Spec/TerminalEntryM.lean`: what an entry that
returns has checked and the numbers it returns, the refusals, and that an account which is not
live is never entered. Integers, no extracted code.

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.TerminalEntryM` gives it.

Proven on the specification only; `Headline.TerminalEntry` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.TerminalEntryM
open RealSpec.SolvencyCheck (INVALID_DATA Obs identityShape)
open RealSpec.ValidateLive (Live validateLive validateLive_ok)

variable {B : Type} {enc : Except Nat B} {s : Sol} {t : TObs} {n : Next}

/-- An account the live check accepts has a last observation of the identity shape. -/
theorem identity_of_live {v : B} (hv : validateLive enc s.live s.obs = .ok v) :
    identityShape s.obs = .ok () := by
  unfold identityShape
  rw [ite_eq_left (validateLive_ok hv).2.2]

/-- An entry that returns: the live check passed, the terminal observation and the account's last
    observation have the identity shape, the four terminal fields are 0 and the observation
    represents the account's funding revision; the nonce and the revision returned are the
    account's plus 1, both below `2^64`. -/
theorem enter_ok (h : enter enc s t = .ok n) :
    (∃ v, validateLive enc s.live s.obs = .ok v) ∧ identityShape t.obs = .ok () ∧
      identityShape s.obs = .ok () ∧ s.terminalAsset = 0 ∧ s.terminalH = 0 ∧
      s.terminalPLo = 0 ∧ s.terminalPHi = 0 ∧ t.fundingRevision = s.fundingRevision ∧
      n.nonce = s.nonce + 1 ∧ n.revision = s.revision + 1 ∧ n.nonce < 2 ^ 64 ∧
      n.revision < 2 ^ 64 := by
  unfold enter at h
  cases hv : validateLive enc s.live s.obs with
  | error c => rw [hv] at h; cases h
  | ok v =>
    rw [hv] at h; dsimp only at h
    cases h1 : identityShape t.obs with
    | error c => rw [h1] at h; cases h
    | ok u1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : identityShape s.obs with
      | error c => rw [h2] at h; cases h
      | ok u2 =>
        rw [h2] at h; dsimp only at h
        by_cases hx : s.terminalAsset ≠ 0 ∨ s.terminalH ≠ 0 ∨ s.terminalPLo ≠ 0 ∨
            s.terminalPHi ≠ 0 ∨ t.fundingRevision ≠ s.fundingRevision
        · rw [ite_eq_left hx] at h; cases h
        rw [ite_eq_right hx] at h
        have hz : s.terminalAsset = 0 ∧ s.terminalH = 0 ∧ s.terminalPLo = 0 ∧
            s.terminalPHi = 0 ∧ t.fundingRevision = s.fundingRevision := by omega
        by_cases hn : 2 ^ 64 ≤ s.nonce + 1
        · rw [ite_eq_left hn] at h; cases h
        rw [ite_eq_right hn] at h
        by_cases hr : 2 ^ 64 ≤ s.revision + 1
        · rw [ite_eq_left hr] at h; cases h
        rw [ite_eq_right hr] at h
        cases h
        exact ⟨⟨v, by first | rfl | exact hv⟩, by first | rfl | exact h1,
          by first | rfl | exact h2, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, rfl, rfl,
          Nat.lt_of_not_le hn, Nat.lt_of_not_le hr⟩

/-- The live check's refusal is the entry's. -/
theorem enter_refuses_live {k : Nat} (hv : validateLive enc s.live s.obs = .error k) :
    enter enc s t = .error k := by
  unfold enter; rw [hv]

/-- An account the live check accepts, with a terminal observation of the identity shape, a
    terminal field not 0 or an observation of another funding revision, is refused with
    `InvalidAccountData`. -/
theorem enter_refuses_state {v : B} (hv : validateLive enc s.live s.obs = .ok v)
    (h1 : identityShape t.obs = .ok ())
    (hx : s.terminalAsset ≠ 0 ∨ s.terminalH ≠ 0 ∨ s.terminalPLo ≠ 0 ∨ s.terminalPHi ≠ 0 ∨
      t.fundingRevision ≠ s.fundingRevision) :
    enter enc s t = .error INVALID_DATA := by
  unfold enter
  rw [hv]; dsimp only
  rw [h1]; dsimp only
  rw [identity_of_live hv]; dsimp only
  rw [ite_eq_left hx]

/-- An account that is not live is never entered, whatever the encoder answers and whatever the
    observation. -/
theorem enter_not_live (hl : s.live.live = false) : ∃ k, enter enc s t = .error k := by
  cases hv : validateLive enc s.live s.obs with
  | error k => exact ⟨k, enter_refuses_live hv⟩
  | ok v =>
    obtain ⟨hr, -⟩ := (validateLive_ok hv).2.1
    rw [hl] at hr
    exact absurd hr Bool.false_ne_true

end RealSpec.TerminalEntryM
