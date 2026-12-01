/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.TerminalEntry
public import Props.TerminalEntry

/-!
# Headline theorems on the extracted `candidate_enter_terminal_observation_only_vnext`

Headline theorems on the extracted `candidate_enter_terminal_observation_only_vnext`
(programs/engine at commit d8a4d29f), from `Interface.TerminalEntry` and the properties in
`Props/TerminalEntry.lean`. An account is read through the fields the entry reads (`sol`).

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.TerminalEntry` gives it.

The theorems take the `Refines` statements of `Interface.TerminalEntry` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.TerminalEntry
open Interface.TerminalEntry RealSpec.TerminalEntryM
open RealSpec.SolvencyCheck (INVALID_DATA identityShape)
open RealSpec.ValidateLive (validateLive validateLive_ok)

variable {m : Model}

/-- When the candidate after its encoding is returned, it is the candidate itself. -/
theorem encThen_ok {c c' : m.S} (h : m.encThen c' = ok (.Ok c)) : c = c' := by
  unfold Model.encThen at h
  cases hx : m.encode c' with
  | ret r =>
    rw [hx, bind_tc_ok] at h
    cases r with
    | Ok v => dsimp only at h; cases Result.ok_injective h; rfl
    | Err e => cases Result.ok_injective h
  | vis i k => rw [hx, bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [hx, bind_tc_div] at h; exact absurd h div_not_ok

/-- A candidate the function returns: the encoder returned on the account, the specification's
    entry returns the nonce and the revision of the candidate, and the candidate is the account with
    the entry's fields written. -/
theorem candidate (h : Refines m) {s : m.S} {t : m.O} {c : m.S}
    (hc : m.candidate_enter_terminal_observation_only_vnext s t = ok (.Ok c)) :
    ∃ y, ∃ a b : Std.U64, m.encode s = ok y ∧
      enter (m.encR y) (m.sol s) (m.tobs t) = .ok ⟨a.val, b.val⟩ ∧ c = m.set s t a b := by
  obtain ⟨y, hy⟩ := h.encodes s t _ hc
  have ha := h.entry s t y hy
  cases hs : enter (m.encR y) (m.sol s) (m.tobs t) with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hc] at he; cases Result.ok_injective he
  | ok n =>
    rw [hs] at ha
    obtain ⟨a, b, h1, h2, hx⟩ := ha
    rw [hc] at hx
    exact ⟨y, a, b, hy, by rw [hs, h1, h2], encThen_ok hx.symm⟩

/-- The candidate is the account with the fields `set` writes, at a nonce and a revision each 1
    above the account's. -/
theorem entry_set (h : Refines m) {s : m.S} {t : m.O} {c : m.S}
    (hc : m.candidate_enter_terminal_observation_only_vnext s t = ok (.Ok c)) :
    ∃ a b : Std.U64, c = m.set s t a b ∧ a.val = (m.sol s).nonce + 1 ∧
      b.val = (m.sol s).revision + 1 := by
  obtain ⟨y, a, b, -, hs, hcs⟩ := candidate h hc
  obtain ⟨-, -, -, -, -, -, -, -, hn, hr, -, -⟩ := enter_ok hs
  exact ⟨a, b, hcs, hn, hr⟩

/-- What the entry checked: the account passed the live check, so it was live, inactive, not
    frozen and with none of its four keys zero; both observations have the identity shape; the
    four terminal fields of the account were 0; and the terminal observation represents the
    account's funding revision. -/
theorem entry_checked (h : Refines m) {s : m.S} {t : m.O} {c : m.S}
    (hc : m.candidate_enter_terminal_observation_only_vnext s t = ok (.Ok c)) :
    (m.sol s).live.ready ∧ identityShape (m.tobs t).obs = .ok () ∧
      identityShape (m.sol s).obs = .ok () ∧ (m.sol s).terminalAsset = 0 ∧
      (m.sol s).terminalH = 0 ∧ (m.sol s).terminalPLo = 0 ∧ (m.sol s).terminalPHi = 0 ∧
      (m.tobs t).fundingRevision = (m.sol s).fundingRevision := by
  obtain ⟨y, a, b, -, hs, -⟩ := candidate h hc
  obtain ⟨⟨v, hv⟩, h1, h2, z1, z2, z3, z4, hf, -⟩ := enter_ok hs
  exact ⟨(validateLive_ok hv).2.1, h1, h2, z1, z2, z3, z4, hf⟩

/-- The candidate after the entry: its status is not live; its last observation is the terminal
    observation; its nonce and its revision are the account's plus 1; its four terminal fields are
    0; and its funding revision is the account's, which the observation represents. -/
theorem candidate_terminal (h : Refines m) {s : m.S} {t : m.O} {c : m.S}
    (hc : m.candidate_enter_terminal_observation_only_vnext s t = ok (.Ok c)) :
    (m.sol c).live.live = false ∧ (m.sol c).obs = (m.tobs t).obs ∧
      (m.sol c).nonce = (m.sol s).nonce + 1 ∧ (m.sol c).revision = (m.sol s).revision + 1 ∧
      (m.sol c).terminalAsset = 0 ∧ (m.sol c).terminalH = 0 ∧ (m.sol c).terminalPLo = 0 ∧
      (m.sol c).terminalPHi = 0 ∧ (m.sol c).fundingRevision = (m.sol s).fundingRevision ∧
      (m.tobs t).fundingRevision = (m.sol s).fundingRevision := by
  obtain ⟨a, b, hcs, hn, hr⟩ := entry_set h hc
  obtain ⟨-, -, -, z1, z2, z3, z4, hf⟩ := entry_checked h hc
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := h.set_reads s t a b
  subst hcs
  exact ⟨r0, r1, r2.trans hn, r3.trans hr, r4.trans z1, r5.trans z2, r6.trans z3, r7.trans z4,
    r8, hf⟩

/-- A candidate of the entry is not entered again: on the candidate, the function returns no
    candidate, whatever the terminal observation. -/
theorem no_second_entry (h : Refines m) {s : m.S} {t : m.O} {c : m.S}
    (hc : m.candidate_enter_terminal_observation_only_vnext s t = ok (.Ok c)) (t' : m.O)
    (c' : m.S) : m.candidate_enter_terminal_observation_only_vnext c t' ≠ ok (.Ok c') := by
  intro hc'
  obtain ⟨y, a, b, -, hs, -⟩ := candidate h hc'
  obtain ⟨k, hk⟩ := enter_not_live (enc := m.encR y) (t := m.tobs t') (candidate_terminal h hc).1
  rw [hk] at hs; cases hs

/-- An account with a terminal field not 0, or a terminal observation of another funding revision,
    is not entered: the function returns no candidate. -/
theorem no_entry_on_state (h : Refines m) {s : m.S} {t : m.O}
    (hx : (m.sol s).terminalAsset ≠ 0 ∨ (m.sol s).terminalH ≠ 0 ∨ (m.sol s).terminalPLo ≠ 0 ∨
      (m.sol s).terminalPHi ≠ 0 ∨ (m.tobs t).fundingRevision ≠ (m.sol s).fundingRevision)
    (c : m.S) : m.candidate_enter_terminal_observation_only_vnext s t ≠ ok (.Ok c) := by
  intro hc
  obtain ⟨-, -, -, z1, z2, z3, z4, hf⟩ := entry_checked h hc
  omega

/-- When the encoder returns on the account, the live check's refusal is the function's. -/
theorem refuses_live (h : Refines m) (s : m.S) (t : m.O) {y : core.result.Result m.B m.E}
    {k : Nat} (hy : m.encode s = ok y)
    (hv : validateLive (m.encR y) (m.sol s).live (m.sol s).obs = .error k) :
    ∃ e, m.candidate_enter_terminal_observation_only_vnext s t = ok (.Err e) ∧ m.code e = k := by
  have ha := h.entry s t y hy
  rw [enter_refuses_live hv] at ha
  exact ha

/-- When the encoder returns on the account, the live check accepts it and the terminal
    observation has the identity shape, a terminal field not 0 or an observation of another funding
    revision is refused with `InvalidAccountData`. -/
theorem refuses_state (h : Refines m) (s : m.S) (t : m.O) {y : core.result.Result m.B m.E}
    {v : m.B} (hy : m.encode s = ok y)
    (hv : validateLive (m.encR y) (m.sol s).live (m.sol s).obs = .ok v)
    (h1 : identityShape (m.tobs t).obs = .ok ())
    (hx : (m.sol s).terminalAsset ≠ 0 ∨ (m.sol s).terminalH ≠ 0 ∨ (m.sol s).terminalPLo ≠ 0 ∨
      (m.sol s).terminalPHi ≠ 0 ∨ (m.tobs t).fundingRevision ≠ (m.sol s).fundingRevision) :
    ∃ e, m.candidate_enter_terminal_observation_only_vnext s t = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  have ha := h.entry s t y hy
  rw [enter_refuses_state hv h1 hx] at ha
  exact ha

end Headline.TerminalEntry
