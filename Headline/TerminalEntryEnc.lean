/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.TerminalEntryEnc
public import Headline.TerminalEntry

/-!
# Headline theorems on `candidate_enter_terminal_observation_only_vnext` and its encoder

Headline theorems on `candidate_enter_terminal_observation_only_vnext` with the solvency encoder
it calls (`Interface.TerminalEntryEnc`): the entry returns on every account and observation, its
candidate is returned exactly when the encoder accepts it, and the statements of
`Headline/TerminalEntry.lean` that assumed that the encoder returns hold with no hypothesis on
the encoder's answer.

Rust source: `accounting/terminal.rs` and `state/accounts.rs` under `programs/engine/src` at commit
d8a4d29f, as `Interface.TerminalEntryEnc` gives it.

The theorems take the `Refines` statements of `Interface.TerminalEntryEnc` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.TerminalEntryEnc
open Interface.TerminalEntryEnc RealSpec.TerminalEntryM
open RealSpec.SolvencyCheck (INVALID_DATA identityShape)
open RealSpec.ValidateLive (validateLive)

variable {m : Model}

/-- `enter` reads whether the encoder returned bytes, not the bytes. -/
theorem enter_bytes {B : Type} (b : B) (s : Sol) (t : TObs) :
    enter (.ok b : Except Nat B) s t = enter (.ok () : Except Nat Unit) s t := by
  unfold enter validateLive RealSpec.SolvencyCheck.identityShape
  by_cases hr : s.live.ready <;> by_cases hi : s.obs.identity <;> simp [hr, hi]

/-- The encoder returns on every account. -/
theorem encode_total (h : Refines m) (s : m.S) : ∃ y, m.encode s = ok y := by
  cases hv : m.valid s
  · obtain ⟨e, he, -⟩ := h.encode_err s hv
    exact ⟨_, he⟩
  · obtain ⟨b, hb⟩ := h.encode_ok s hv
    exact ⟨_, hb⟩

/-- A candidate after its encoding is returned when the encoder accepts it, and refused with
    `InvalidAccountData` otherwise. -/
theorem encThen_valid (h : Refines m) (c : m.S) :
    (m.valid c = true ∧ m.encThen c = ok (.Ok c)) ∨
      (m.valid c = false ∧ ∃ e, m.encThen c = ok (.Err e) ∧ m.code e = INVALID_DATA) := by
  cases hv : m.valid c
  · obtain ⟨e, he, hc⟩ := h.encode_err c hv
    refine Or.inr ⟨rfl, e, ?_, hc⟩
    unfold Interface.TerminalEntry.Model.encThen
    rw [he, bind_tc_ok]
  · obtain ⟨b, hb⟩ := h.encode_ok c hv
    refine Or.inl ⟨rfl, ?_⟩
    unfold Interface.TerminalEntry.Model.encThen
    rw [hb, bind_tc_ok]

/-- On every account and observation, the entry returns (it never panics) and answers as
    `Model.spec`, with the candidate's encoding resolved as `Model.Final` says: on an account the
    encoder accepts, `enter` of `Spec/TerminalEntryM.lean`, the candidate returned when the encoder
    accepts it and refused with `InvalidAccountData` otherwise; `InvalidAccountData` on the other
    accounts. -/
theorem answer (h : Refines m) (s : m.S) (t : m.O) :
    m.Final s t (m.candidate_enter_terminal_observation_only_vnext s t) (m.spec s t) := by
  unfold Model.spec
  cases hv : m.valid s
  · obtain ⟨e, he, hc⟩ := h.encode_err s hv
    have ha := h.base.entry s t _ he
    have hs : enter (m.toModel.encR (.Err e)) (m.sol s) (m.tobs t) = .error INVALID_DATA := by
      rw [← hc]
      rfl
    rw [hs] at ha
    exact ha
  · obtain ⟨b, hb⟩ := h.encode_ok s hv
    have ha := h.base.entry s t _ hb
    rw [show m.toModel.encR (.Ok b) = .ok b from rfl, enter_bytes] at ha
    show m.Final s t (m.candidate_enter_terminal_observation_only_vnext s t)
      (enter (.ok () : Except Nat Unit) (m.sol s) (m.tobs t))
    cases hs : enter (.ok () : Except Nat Unit) (m.sol s) (m.tobs t) with
    | error k =>
      rw [hs] at ha
      exact ha
    | ok n =>
      rw [hs] at ha
      obtain ⟨a, b', h1, h2, hx⟩ := ha
      refine ⟨a, b', h1, h2, ?_⟩
      rw [hx]
      exact encThen_valid h (m.set s t a b')

/-- The entry returns on every account and observation. -/
theorem returns (h : Refines m) (s : m.S) (t : m.O) :
    ∃ r, m.candidate_enter_terminal_observation_only_vnext s t = ok r := by
  have ha := answer h s t
  cases hs : m.spec s t with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    exact ⟨_, he⟩
  | ok n =>
    rw [hs] at ha
    obtain ⟨a, b, -, -, ⟨-, hx⟩ | ⟨-, e, hx, -⟩⟩ := ha
    · exact ⟨_, hx⟩
    · exact ⟨_, hx⟩

/-- An account the encoder refuses (one `validate_intrinsic` refuses, or whose last joint
    observation `validate_common` refuses) is refused with `InvalidAccountData`, whatever the
    observation. -/
theorem invalid_refused (h : Refines m) {s : m.S} (hv : m.valid s = false) (t : m.O) :
    ∃ e, m.candidate_enter_terminal_observation_only_vnext s t = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  obtain ⟨e, he, hc⟩ := h.encode_err s hv
  have ha := h.base.entry s t _ he
  have hs : enter (m.toModel.encR (.Err e)) (m.sol s) (m.tobs t) = .error INVALID_DATA := by
    rw [← hc]
    rfl
  rw [hs] at ha
  exact ha

/-- A candidate the entry returns comes from an account the encoder accepts, and the encoder
    accepts the candidate: `validate_intrinsic` accepts it and `validate_common` accepts its last
    joint observation, the terminal observation. -/
theorem candidate_valid (h : Refines m) {s : m.S} {t : m.O} {c : m.S}
    (hc : m.candidate_enter_terminal_observation_only_vnext s t = ok (.Ok c)) :
    m.valid s = true ∧ m.valid c = true := by
  refine ⟨?_, ?_⟩
  · cases hv : m.valid s
    · obtain ⟨e, he, -⟩ := invalid_refused h hv t
      rw [he] at hc
      cases Result.ok_injective hc
    · rfl
  · obtain ⟨y, hy⟩ := h.base.encodes s t _ hc
    have ha := h.base.entry s t y hy
    cases hs : enter (m.toModel.encR y) (m.sol s) (m.tobs t) with
    | error k =>
      rw [hs] at ha
      obtain ⟨e, he, -⟩ := ha
      rw [hc] at he
      cases Result.ok_injective he
    | ok n =>
      rw [hs] at ha
      obtain ⟨a, b, -, -, hx⟩ := ha
      rw [hc] at hx
      rcases encThen_valid h (m.set s t a b) with ⟨hv', he'⟩ | ⟨-, e, he', -⟩
      · rw [he'] at hx
        cases Result.ok_injective hx
        exact hv'
      · rw [he'] at hx
        cases Result.ok_injective hx

/-- On an account the encoder accepts, the live check's refusal is the function's. -/
theorem refuses_live (h : Refines m) {s : m.S} (hv : m.valid s = true) (t : m.O) {k : Nat}
    (hl : validateLive (.ok () : Except Nat Unit) (m.sol s).live (m.sol s).obs = .error k) :
    ∃ e, m.candidate_enter_terminal_observation_only_vnext s t = ok (.Err e) ∧ m.code e = k := by
  obtain ⟨b, hb⟩ := h.encode_ok s hv
  have ha := h.base.entry s t _ hb
  rw [show m.toModel.encR (.Ok b) = .ok b from rfl, enter_bytes, enter_refuses_live hl] at ha
  exact ha

/-- On an account the encoder accepts and the live check accepts, with a terminal observation of
    the identity shape, a terminal field not 0 or an observation of another funding revision is
    refused with `InvalidAccountData`. -/
theorem refuses_state (h : Refines m) {s : m.S} (hv : m.valid s = true) (t : m.O)
    (hl : validateLive (.ok () : Except Nat Unit) (m.sol s).live (m.sol s).obs = .ok ())
    (h1 : identityShape (m.tobs t).obs = .ok ())
    (hx : (m.sol s).terminalAsset ≠ 0 ∨ (m.sol s).terminalH ≠ 0 ∨ (m.sol s).terminalPLo ≠ 0 ∨
      (m.sol s).terminalPHi ≠ 0 ∨ (m.tobs t).fundingRevision ≠ (m.sol s).fundingRevision) :
    ∃ e, m.candidate_enter_terminal_observation_only_vnext s t = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  obtain ⟨b, hb⟩ := h.encode_ok s hv
  have ha := h.base.entry s t _ hb
  rw [show m.toModel.encR (.Ok b) = .ok b from rfl, enter_bytes,
    enter_refuses_state hl h1 hx] at ha
  exact ha

end Headline.TerminalEntryEnc
