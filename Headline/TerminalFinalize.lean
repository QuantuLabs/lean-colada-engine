/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.TerminalFinalize

/-!
# Headline theorems on the extracted `terminal_finalize_economic_position`

Headline theorems on the extracted `terminal_finalize_economic_position` of
`Interface.TerminalFinalize`, from the specification of `Spec/TerminalFinalize.lean`.

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.TerminalFinalize` gives it.

The theorems take the `Refines` statements of `Interface.TerminalFinalize` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.TerminalFinalize
open Interface.TerminalFinalize RealSpec.TerminalFinalize

variable {m : Model}

/-- A position returned by the terminal finalize is the position given, or that position with its
    entry notional set to 0; either way it reads as the position given with an entry notional of
    0 and every other field unchanged. -/
theorem ok_notional_zero (h : Refines m) {p q : m.P} {b : m.B}
    (he : m.encode p = ok (.Ok b))
    (hx : m.terminal_finalize_economic_position p = ok (.Ok q)) :
    (q = p ∨ q = m.clearNotional p) ∧ m.pos q = { m.pos p with notional := 0 } := by
  have hs := (h.finalize p b he).ok_spec hx
  unfold Model.spec at hs
  cases hf : finalize (m.pos p) with
  | error c => rw [hf] at hs; cases hs
  | ok v =>
    cases v with
    | true =>
      rw [hf] at hs
      have hq : q = m.clearNotional p := (Except.ok.inj hs).symm
      exact ⟨Or.inr hq, by rw [hq]; exact h.clear p⟩
    | false =>
      rw [hf] at hs
      have hq : q = p := (Except.ok.inj hs).symm
      have hn := finalize_false_notional hf
      refine ⟨Or.inl hq, ?_⟩
      rw [hq]
      cases e : m.pos p
      rw [e] at hn
      simp only at hn
      rw [hn]

/-- In a pending episode, a position that is neither collected nor finalized (vacant,
    initialized, open or liquidated) is refused with `OperationSequenceMismatch`. -/
theorem pending_status_refused (h : Refines m) {p : m.P} {b : m.B}
    (he : m.encode p = ok (.Ok b)) (hp : (m.pos p).pending = 1)
    (hc : (m.pos p).status ≠ .collected) (hf : (m.pos p).status ≠ .finalized) :
    ∃ e, m.terminal_finalize_economic_position p = ok (.Err e) ∧ m.code e = SEQUENCE :=
  (h.finalize p b he).spec_err (by
    unfold Model.spec finalize
    rw [if_pos hp]
    cases hs : (m.pos p).status <;> simp_all)

/-- In a pending episode, a finalized position that still carries a transition nonce, a size, an
    entry price or notional, a pnl or funding remainder, a funding checkpoint, allocated atoms or
    a terminal gross credit is refused with `OperationSequenceMismatch`. -/
theorem pending_finalized_refused (h : Refines m) {p : m.P} {b : m.B}
    (he : m.encode p = ok (.Ok b)) (hp : (m.pos p).pending = 1)
    (hf : (m.pos p).status = .finalized) (hn : ¬ (m.pos p).empty) :
    ∃ e, m.terminal_finalize_economic_position p = ok (.Err e) ∧ m.code e = SEQUENCE :=
  (h.finalize p b he).spec_err (by
    unfold Model.spec finalize
    rw [if_pos hp, hf]
    simp only
    rw [if_neg hn])

/-- Outside a pending episode, a position with an entry notional is refused with
    `InvalidAccountData`. -/
theorem settled_notional_refused (h : Refines m) {p : m.P} {b : m.B}
    (he : m.encode p = ok (.Ok b)) (hp : (m.pos p).pending ≠ 1) (hn : (m.pos p).notional ≠ 0) :
    ∃ e, m.terminal_finalize_economic_position p = ok (.Err e) ∧ m.code e = INVALID_DATA :=
  (h.finalize p b he).spec_err (by
    unfold Model.spec finalize
    rw [if_neg hp, if_pos hn])

/-- The terminal finalize lets a position through exactly when, in a pending episode, it is
    collected, or finalized and carrying nothing, or, outside a pending episode, its entry
    notional is 0. -/
theorem ok_iff (h : Refines m) {p : m.P} {b : m.B} (he : m.encode p = ok (.Ok b)) :
    (∃ q, m.terminal_finalize_economic_position p = ok (.Ok q)) ↔
      ((m.pos p).pending = 1 ∧ ((m.pos p).status = .collected ∨
          ((m.pos p).status = .finalized ∧ (m.pos p).empty))) ∨
        ((m.pos p).pending ≠ 1 ∧ (m.pos p).notional = 0) := by
  obtain ⟨r, hr, hrs⟩ := h.finalize p b he
  unfold Model.spec finalize at hrs
  constructor
  · rintro ⟨q, hq⟩
    rw [hq] at hr
    have := Result.ok_injective hr
    subst this
    by_cases hp : (m.pos p).pending = 1
    · rw [if_pos hp] at hrs
      refine Or.inl ⟨hp, ?_⟩
      cases hs : (m.pos p).status <;> rw [hs] at hrs <;> simp only at hrs <;>
        first | exact Or.inl rfl | skip
      all_goals first
        | cases hrs
        | (by_cases he' : (m.pos p).empty
           · exact Or.inr ⟨rfl, he'⟩
           · rw [if_neg he'] at hrs; cases hrs)
    · rw [if_neg hp] at hrs
      refine Or.inr ⟨hp, ?_⟩
      by_cases hn : (m.pos p).notional ≠ 0
      · rw [if_pos hn] at hrs; cases hrs
      · exact Decidable.byContradiction hn
  · intro hc
    cases r with
    | Ok v => exact ⟨v, hr⟩
    | Err e =>
      exfalso
      rcases hc with ⟨hp, hs | ⟨hs, he'⟩⟩ | ⟨hp, hn⟩
      · rw [if_pos hp, hs] at hrs; cases hrs
      · rw [if_pos hp, hs] at hrs; simp only at hrs; rw [if_pos he'] at hrs; cases hrs
      · rw [if_neg hp, if_neg (by simpa using hn)] at hrs; cases hrs

end Headline.TerminalFinalize
