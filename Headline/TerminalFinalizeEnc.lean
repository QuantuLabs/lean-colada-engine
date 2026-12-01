/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.TerminalFinalizeEnc
public import Headline.TerminalFinalize

/-!
# Headline theorems on `terminal_finalize_economic_position` and its position encoder

Headline theorems on `terminal_finalize_economic_position` with the position encoder it calls
(`Interface.TerminalFinalizeEnc`): the statements of `Headline/TerminalFinalize.lean` on every
position, with no hypothesis on the encoder's answer.

Rust source: `accounting/terminal.rs` and `state/accounts.rs` under `programs/engine/src` at commit
d8a4d29f, as `Interface.TerminalFinalizeEnc` gives it.

The theorems take the `Refines` statements of `Interface.TerminalFinalizeEnc` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.TerminalFinalizeEnc
open Interface.TerminalFinalizeEnc RealSpec.TerminalFinalize

variable {m : Model}

/-- On every position, the terminal finalize returns (it never panics) and answers as
    `Model.answer`: the specification of `Spec/TerminalFinalize.lean` on a position the encoder
    accepts, `InvalidAccountData` on the others. -/
theorem answer (h : Refines m) (p : m.P) :
    Interface.Refines m.code (m.terminal_finalize_economic_position p) id (m.answer p) := by
  unfold Model.answer
  cases hv : m.valid p
  · obtain ⟨e, he, hc⟩ := h.encode_err p hv
    exact ⟨.Err e, h.base.encode_err p e he, by simp [Interface.readR, hc]⟩
  · obtain ⟨b, hb⟩ := h.encode_ok p hv
    simpa using h.base.finalize p b hb

/-- A position the encoder refuses (a locked fee other than 0 or 100 to 5,000 bps, or a position
    `validate_intrinsic` refuses) is refused with `InvalidAccountData`. -/
theorem invalid_refused (h : Refines m) {p : m.P} (hv : m.valid p = false) :
    ∃ e, m.terminal_finalize_economic_position p = ok (.Err e) ∧ m.code e = INVALID_DATA := by
  obtain ⟨e, he, hc⟩ := h.encode_err p hv
  exact ⟨e, h.base.encode_err p e he, hc⟩

/-- A position returned by the terminal finalize is the position given, or that position with its
    entry notional set to 0; either way it reads as the position given with an entry notional of
    0 and every other field unchanged. -/
theorem ok_notional_zero (h : Refines m) {p q : m.P}
    (hx : m.terminal_finalize_economic_position p = ok (.Ok q)) :
    (q = p ∨ q = m.clearNotional p) ∧ m.pos q = { m.pos p with notional := 0 } := by
  cases hv : m.valid p
  · obtain ⟨e, he, -⟩ := invalid_refused h hv
    rw [he] at hx
    cases Result.ok_injective hx
  · obtain ⟨b, hb⟩ := h.encode_ok p hv
    exact Headline.TerminalFinalize.ok_notional_zero h.base hb hx

/-- On a position the encoder accepts, in a pending episode, a position that is neither collected
    nor finalized is refused with `OperationSequenceMismatch`. -/
theorem pending_status_refused (h : Refines m) {p : m.P} (hv : m.valid p = true)
    (hp : (m.pos p).pending = 1) (hc : (m.pos p).status ≠ .collected)
    (hf : (m.pos p).status ≠ .finalized) :
    ∃ e, m.terminal_finalize_economic_position p = ok (.Err e) ∧ m.code e = SEQUENCE := by
  obtain ⟨b, hb⟩ := h.encode_ok p hv
  exact Headline.TerminalFinalize.pending_status_refused h.base hb hp hc hf

/-- On a position the encoder accepts, in a pending episode, a finalized position that still
    carries a transition nonce, a size, an entry price or notional, a pnl or funding remainder, a
    funding checkpoint, allocated atoms or a terminal gross credit is refused with
    `OperationSequenceMismatch`. -/
theorem pending_finalized_refused (h : Refines m) {p : m.P} (hv : m.valid p = true)
    (hp : (m.pos p).pending = 1) (hf : (m.pos p).status = .finalized)
    (hn : ¬ (m.pos p).empty) :
    ∃ e, m.terminal_finalize_economic_position p = ok (.Err e) ∧ m.code e = SEQUENCE := by
  obtain ⟨b, hb⟩ := h.encode_ok p hv
  exact Headline.TerminalFinalize.pending_finalized_refused h.base hb hp hf hn

/-- On a position the encoder accepts, outside a pending episode, a position with an entry
    notional is refused with `InvalidAccountData`. -/
theorem settled_notional_refused (h : Refines m) {p : m.P} (hv : m.valid p = true)
    (hp : (m.pos p).pending ≠ 1) (hn : (m.pos p).notional ≠ 0) :
    ∃ e, m.terminal_finalize_economic_position p = ok (.Err e) ∧ m.code e = INVALID_DATA := by
  obtain ⟨b, hb⟩ := h.encode_ok p hv
  exact Headline.TerminalFinalize.settled_notional_refused h.base hb hp hn

/-- The terminal finalize lets a position through exactly when the encoder accepts it and, in a
    pending episode, it is collected, or finalized and carrying nothing, or, outside a pending
    episode, its entry notional is 0. -/
theorem ok_iff (h : Refines m) (p : m.P) :
    (∃ q, m.terminal_finalize_economic_position p = ok (.Ok q)) ↔
      m.valid p = true ∧
        (((m.pos p).pending = 1 ∧ ((m.pos p).status = .collected ∨
            ((m.pos p).status = .finalized ∧ (m.pos p).empty))) ∨
          ((m.pos p).pending ≠ 1 ∧ (m.pos p).notional = 0)) := by
  cases hv : m.valid p
  · obtain ⟨e, he, -⟩ := invalid_refused h hv
    rw [he]
    simp
  · obtain ⟨b, hb⟩ := h.encode_ok p hv
    rw [Headline.TerminalFinalize.ok_iff h.base hb]
    simp

end Headline.TerminalFinalizeEnc
