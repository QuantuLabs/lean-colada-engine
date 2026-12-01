/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Freeze
public import Headline.FreezeCore

/-!
# Headline theorems on the extracted `candidate_freeze_terminal_coverage_vnext`

Headline theorems on the extracted `candidate_freeze_terminal_coverage_vnext`
(programs/engine at commit d8a4d29f), from `Interface.Freeze` and the headline theorems of the
freeze (`Headline/FreezeCore.lean`): the function answers as the hand specification `freezeW`;
a returned candidate is the freeze's, with what the freeze writes and covers; what a returned
candidate requires; and the refusals.

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.Freeze` gives it.

The theorems take the `Refines` statements of `Interface.Freeze` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Freeze
open Interface.Freeze RealSpec.FreezeCoreM RealSpec.FreezeM
open RealSpec.CloseoutCap (narrow)

variable {m : Model}

/-- For each answer of the conversion, the function answers as the hand specification `freezeW`
    on the fields read: a refusal of the same code, or a candidate with the fields the freeze
    writes and the other fields of the solvency account, after its encoding. -/
theorem answer (h : Refines m) (mg : m.base.Mg) (s : m.base.S) (b : m.Bk) (p : m.Ps)
    (mi : Std.I64) (mc : Std.U32) (d : Std.U8) (x : m.base.Q)
    (hx : m.base.quote mg s d = ok x) :
    m.base.Answer s (m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d)
      (freezeW (m.base.quoteR x) (m.rdP b p) (m.base.inp mg s mi mc)) := by
  cases hs : shape (m.rdP b p) with
  | false =>
    rw [freezeW_shape hs]
    exact h.shape_refuses mg s b p mi mc d hs
  | true =>
    rw [freezeW_core hs, h.shape_core mg s b p mi mc d hs]
    exact h.base.freeze mg s mi mc d x hx

/-- A candidate the function returns: the bucket and the position pass the tests, and the freeze
    returns the same candidate. -/
theorem core_of_ok (h : Refines m) {mg : m.base.Mg} {s c : m.base.S} {b : m.Bk} {p : m.Ps}
    {mi : Std.I64} {mc : Std.U32} {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Ok c)) :
    shape (m.rdP b p) = true ∧
      m.base.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Ok c) := by
  cases hs : shape (m.rdP b p) with
  | false =>
    obtain ⟨e, he, -⟩ := h.shape_refuses mg s b p mi mc d hs
    rw [hc] at he; cases Result.ok_injective he
  | true =>
    refine ⟨rfl, ?_⟩
    rw [← h.shape_core mg s b p mi mc d hs]; exact hc

/-- What the function writes, as the freeze: the terminal asset is the quote value of the backing
    at the lower price, narrowed to 64 bits and capped at the terminal positive quote total; the
    coverage is that of the asset over the total; the terminal prices and the funding freeze slot
    are those of the last observation; the phase is `ClaimsReady`; the transition nonce and the
    solvency revision grow by 1, below `2^64`; and no other field changes. -/
theorem writes (h : Refines m) {mg : m.base.Mg} {s c : m.base.S} {b : m.Bk} {p : m.Ps}
    {mi : Std.I64} {mc : Std.U32} {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Ok c)) :
    ∃ x w, m.base.quote mg s d = ok x ∧ m.base.quoteR x = .ok w ∧
      (m.base.frozen c).asset = min (narrow w) (m.base.rd mg s).total ∧
      (m.base.frozen c).coverage = coverage (m.base.frozen c).asset (m.base.rd mg s).total ∧
      (m.base.frozen c).pLo = (m.base.obs s).1 ∧ (m.base.frozen c).pHi = (m.base.obs s).2.1 ∧
      (m.base.frozen c).frozenAt = (m.base.obs s).2.2 ∧ (m.base.frozen c).claimsReady = true ∧
      (m.base.frozen c).nonce = (m.base.rd mg s).nonce + 1 ∧ (m.base.frozen c).nonce < 2 ^ 64 ∧
      (m.base.frozen c).revision = (m.base.rd mg s).revision + 1 ∧
      (m.base.frozen c).revision < 2 ^ 64 ∧ m.base.rest c = m.base.rest s :=
  Headline.FreezeCore.writes h.base (core_of_ok h hc).2

/-- What the function covers, as the freeze: the terminal asset is at most the total; the coverage
    is at most `2^64`, `2^64` for a total of 0, and otherwise the asset over the total in Q64
    rounded down; for a nonzero total the coverage is `2^64` exactly when the asset is the whole
    total; and with a funded loss the asset is the whole total and the coverage `2^64`. -/
theorem covers (h : Refines m) {mg : m.base.Mg} {s c : m.base.S} {b : m.Bk} {p : m.Ps}
    {mi : Std.I64} {mc : Std.U32} {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Ok c)) :
    (m.base.frozen c).asset ≤ (m.base.rd mg s).total ∧ (m.base.frozen c).coverage ≤ 2 ^ 64 ∧
    ((m.base.rd mg s).total = 0 → (m.base.frozen c).coverage = 2 ^ 64) ∧
    ((m.base.rd mg s).total ≠ 0 →
      (m.base.frozen c).coverage * (m.base.rd mg s).total ≤ (m.base.frozen c).asset * 2 ^ 64 ∧
      (m.base.frozen c).asset * 2 ^ 64 <
        ((m.base.frozen c).coverage + 1) * (m.base.rd mg s).total) ∧
    ((m.base.rd mg s).total ≠ 0 →
      ((m.base.frozen c).coverage = 2 ^ 64 ↔ (m.base.frozen c).asset = (m.base.rd mg s).total)) ∧
    ((m.base.rd mg s).fundedLoss = true →
      (m.base.frozen c).asset = (m.base.rd mg s).total ∧ (m.base.frozen c).coverage = 2 ^ 64) :=
  Headline.FreezeCore.covers h.base (core_of_ok h hc).2

/-- What a returned candidate requires: the bucket holds no allocated atoms and no open unsettled
    position; the position holds no size, entry price, entry notional, funding checkpoint, funding
    remainder or allocated atoms, and it is initialized with nothing written, or collected or
    finalized; the two accounts are linked; and the seventeen tests of the freeze hold. -/
theorem requires (h : Refines m) {mg : m.base.Mg} {s c : m.base.S} {b : m.Bk} {p : m.Ps}
    {mi : Std.I64} {mc : Std.U32} {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Ok c)) :
    (m.rdP b p).bucketAllocated = 0 ∧ (m.rdP b p).bucketOpen = 0 ∧ (m.rdP b p).size = 0 ∧
    (m.rdP b p).entryPrice = 0 ∧ (m.rdP b p).entryNotional = 0 ∧
    (m.rdP b p).fundingCheckpoint = 0 ∧ (m.rdP b p).fundingRemainder = 0 ∧
    (m.rdP b p).allocated = 0 ∧
    (pristine (m.rdP b p) = true ∨ (m.rdP b p).collectedOrFinalized = true) ∧
    (m.base.rd mg s).linked = true ∧ ready (m.base.inp mg s mi mc) = true := by
  obtain ⟨hs, hk⟩ := core_of_ok h hc
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := (shape_iff _).1 hs
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, Headline.FreezeCore.requires h.base hk⟩

/-- A bucket or a position that fails a test is refused with `OperationSequenceMismatch`, before
    the link and the tests of the freeze. -/
theorem refuses_shape (h : Refines m) (mg : m.base.Mg) (s : m.base.S) (b : m.Bk) (p : m.Ps)
    (mi : Std.I64) (mc : Std.U32) (d : Std.U8) (hs : shape (m.rdP b p) = false) :
    ∃ e, m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Err e) ∧
      m.base.code e = SEQUENCE :=
  h.shape_refuses mg s b p mi mc d hs

/-- With a bucket and a position that pass the tests, accounts that are not linked are refused
    with `CollateralProfileMismatch`. -/
theorem refuses_link (h : Refines m) (mg : m.base.Mg) (s : m.base.S) (b : m.Bk) (p : m.Ps)
    (mi : Std.I64) (mc : Std.U32) (d : Std.U8) (hs : shape (m.rdP b p) = true)
    (hl : (m.base.rd mg s).linked = false) :
    ∃ e, m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Err e) ∧
      m.base.code e = PROFILE := by
  rw [h.shape_core mg s b p mi mc d hs]
  exact Headline.FreezeCore.refuses_link h.base mg s mi mc d hl

/-- With a bucket and a position that pass the tests, linked accounts that fail one of the
    seventeen tests of the freeze are refused with `OperationSequenceMismatch`. -/
theorem refuses_ready (h : Refines m) (mg : m.base.Mg) (s : m.base.S) (b : m.Bk) (p : m.Ps)
    (mi : Std.I64) (mc : Std.U32) (d : Std.U8) (hs : shape (m.rdP b p) = true)
    (hl : (m.base.rd mg s).linked = true) (hr : ready (m.base.inp mg s mi mc) = false) :
    ∃ e, m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Err e) ∧
      m.base.code e = SEQUENCE := by
  rw [h.shape_core mg s b p mi mc d hs]
  exact Headline.FreezeCore.refuses_ready h.base mg s mi mc d hl hr

end Headline.Freeze
