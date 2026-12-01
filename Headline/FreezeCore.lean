/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.FreezeCore
public import Props.FreezeCore

/-!
# Headline theorems on the extracted `candidate_freeze_terminal_coverage_core_vnext`

Headline theorems on the extracted `candidate_freeze_terminal_coverage_core_vnext`
(programs/engine at commit d8a4d29f), from `Interface.FreezeCore` and the properties in
`Props/FreezeCore.lean`: what the freeze writes and no other field, what its coverage says, what
it requires, and its refusals. The accounts are read through the fields the freeze reads (`rd`)
and writes (`frozen`).

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.FreezeCore` gives it.

The theorems take the `Refines` statements of `Interface.FreezeCore` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.FreezeCore
open Interface.FreezeCore RealSpec.FreezeCoreM
open RealSpec.CloseoutCap (narrow)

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

/-- A candidate the freeze returns is the answer of the specification for the conversion's
    answer: its written fields are those of `freeze`, and its other fields are those of the
    solvency account. -/
theorem candidate (h : Refines m) {mg : m.Mg} {s c : m.S} {mi : Std.I64} {mc : Std.U32}
    {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Ok c)) :
    ∃ x o, m.quote mg s d = ok x ∧ freeze (m.quoteR x) (m.inp mg s mi mc) = .ok o ∧
      m.frozen c = m.writes s o ∧ m.rest c = m.rest s := by
  obtain ⟨x, hx⟩ := h.quotes mg s mi mc d c hc
  have ha := h.freeze mg s mi mc d x hx
  cases hs : freeze (m.quoteR x) (m.inp mg s mi mc) with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hc] at he; cases Result.ok_injective he
  | ok o =>
    rw [hs] at ha
    obtain ⟨c', h1, h2, h3⟩ := ha
    rw [hc] at h3
    have hcc := encThen_ok h3.symm
    subst hcc
    exact ⟨x, o, hx, hs, h1, h2⟩

/-- What the freeze writes: the terminal asset is the quote value of the backing at the lower
    price, narrowed to 64 bits and capped at the terminal positive quote total; the coverage is
    that of the asset over the total; the terminal prices and the funding freeze slot are those of
    the last observation; the phase is `ClaimsReady`; the transition nonce and the solvency
    revision grow by 1, below `2^64`; and no other field changes. -/
theorem writes (h : Refines m) {mg : m.Mg} {s c : m.S} {mi : Std.I64} {mc : Std.U32}
    {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Ok c)) :
    ∃ x w, m.quote mg s d = ok x ∧ m.quoteR x = .ok w ∧
      (m.frozen c).asset = min (narrow w) (m.rd mg s).total ∧
      (m.frozen c).coverage = coverage (m.frozen c).asset (m.rd mg s).total ∧
      (m.frozen c).pLo = (m.obs s).1 ∧ (m.frozen c).pHi = (m.obs s).2.1 ∧
      (m.frozen c).frozenAt = (m.obs s).2.2 ∧ (m.frozen c).claimsReady = true ∧
      (m.frozen c).nonce = (m.rd mg s).nonce + 1 ∧ (m.frozen c).nonce < 2 ^ 64 ∧
      (m.frozen c).revision = (m.rd mg s).revision + 1 ∧ (m.frozen c).revision < 2 ^ 64 ∧
      m.rest c = m.rest s := by
  obtain ⟨x, o, hx, hf, hw, hr⟩ := candidate h hc
  obtain ⟨-, w, hq, ha, hcv, -, hn, hnl, hv, hvl⟩ := freeze_ok hf
  rw [hw]
  exact ⟨x, w, hx, hq, ha, hcv, rfl, rfl, rfl, rfl, hn, hnl, hv, hvl, hr⟩

/-- What the freeze covers: the terminal asset is at most the total; the coverage is at most
    `2^64`, `2^64` for a total of 0, and otherwise the asset over the total in Q64 rounded down;
    for a nonzero total the coverage is `2^64` exactly when the asset is the whole total; and with
    a funded loss the asset is the whole total and the coverage `2^64`. -/
theorem covers (h : Refines m) {mg : m.Mg} {s c : m.S} {mi : Std.I64} {mc : Std.U32}
    {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Ok c)) :
    (m.frozen c).asset ≤ (m.rd mg s).total ∧ (m.frozen c).coverage ≤ 2 ^ 64 ∧
    ((m.rd mg s).total = 0 → (m.frozen c).coverage = 2 ^ 64) ∧
    ((m.rd mg s).total ≠ 0 →
      (m.frozen c).coverage * (m.rd mg s).total ≤ (m.frozen c).asset * 2 ^ 64 ∧
      (m.frozen c).asset * 2 ^ 64 < ((m.frozen c).coverage + 1) * (m.rd mg s).total) ∧
    ((m.rd mg s).total ≠ 0 →
      ((m.frozen c).coverage = 2 ^ 64 ↔ (m.frozen c).asset = (m.rd mg s).total)) ∧
    ((m.rd mg s).fundedLoss = true →
      (m.frozen c).asset = (m.rd mg s).total ∧ (m.frozen c).coverage = 2 ^ 64) := by
  obtain ⟨x, o, -, hf, hw, -⟩ := candidate h hc
  rw [hw]
  have hcov := freeze_covers hf
  exact hcov

/-- What a returned freeze requires: the two accounts are linked, and the seventeen tests hold
    (with the matcher inventory and obligation count given). -/
theorem requires (h : Refines m) {mg : m.Mg} {s c : m.S} {mi : Std.I64} {mc : Std.U32}
    {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Ok c)) :
    (m.rd mg s).linked = true ∧ ready (m.inp mg s mi mc) = true := by
  obtain ⟨x, o, -, hf, -, -⟩ := candidate h hc
  exact checks_ok (freeze_ok hf).1

/-- Accounts that are not linked are refused with `CollateralProfileMismatch`. -/
theorem refuses_link (h : Refines m) (mg : m.Mg) (s : m.S) (mi : Std.I64) (mc : Std.U32)
    (d : Std.U8) (hl : (m.rd mg s).linked = false) :
    ∃ e, m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Err e) ∧
      m.code e = PROFILE :=
  h.refuses mg s mi mc d PROFILE (checks_link (i := m.inp mg s mi mc) hl)

/-- Linked accounts that fail one of the seventeen tests are refused with
    `OperationSequenceMismatch`. -/
theorem refuses_ready (h : Refines m) (mg : m.Mg) (s : m.S) (mi : Std.I64) (mc : Std.U32)
    (d : Std.U8) (hl : (m.rd mg s).linked = true) (hr : ready (m.inp mg s mi mc) = false) :
    ∃ e, m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Err e) ∧
      m.code e = SEQUENCE :=
  h.refuses mg s mi mc d SEQUENCE (checks_ready (i := m.inp mg s mi mc) hl hr)

end Headline.FreezeCore
