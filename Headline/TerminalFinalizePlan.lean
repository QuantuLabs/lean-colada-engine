/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.TerminalFinalizePlan
public import Headline.LiveClose

/-!
# Headline theorems on the extracted terminal finalize planner `plan_terminal_finalize_vnext`

Headline theorems on the extracted terminal finalize planner `plan_terminal_finalize_vnext`,
from `Interface.TerminalFinalizePlan` and the specification of `Spec/TerminalFinalizePlan.lean`.

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit f1d121a7, as
`Interface.TerminalFinalizePlan` gives it.

The theorems take the `Refines` statements of `Interface.TerminalFinalizePlan` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.TerminalFinalizePlan
open Interface.TerminalFinalizePlan
open RealSpec.LiveClose
open RealSpec.TerminalFinalizePlan
open RealSpec.OpenAllocation (Margin)
open ColadaEngineM (quoteE6FloorWide)
open Interface.Ring (plan)
open Headline.LiveClose (ite_err)

/-- What an accepted finalize plans, by the specification: `h` is at most `2^64`; the payable
    credit is the gross credit times `h` over `2^64`, at most the gross credit and equal to it
    without haircut; the fee is that of `terminalFee`; the claim and the fee claim are the payable
    credit and the fee in atoms at the terminal high price, rounded down; the owner receives the
    claim less the fee claim, credited to the owner's ring, the fee claim to the fee ring; under a
    haircut no fee claim is paid; the claim is at most the margin's backing, moves from the backing
    to the claims payable and their sum is unchanged; the impairment and the quote value counted
    for the claim make the gross credit; the bad debt is that of `nextBadDebt`; the gross credit
    leaves the terminal positive total; no beneficiary reward; the position moves to its next final
    nonce. -/
theorem finalize_ok {g : Margin} {st : Bool} {ts : TermS} {t : RealSpec.LiveClose.Bucket}
    {p : TermP} {sS : Bool} {dec issue : Nat} {cl : Bool} {c : Final}
    (h : finalize g st ts t p sS dec issue cl = .ok c) :
    ts.h ≤ Q64 ∧
    c.payable = p.gross * ts.h / Q64 ∧ c.payable ≤ p.gross ∧ (ts.h = Q64 → c.payable = p.gross) ∧
    terminalFee ts.h c.payable p.minPnl p.feeBps = .ok c.fee ∧
    payout c.payable ts.pHi dec = .ok c.claim ∧
    payout c.fee ts.pHi dec = .ok c.feeClaim ∧
    c.ownerClaim + c.feeClaim = c.claim ∧
    plan t.owner.ring t.owner.mature t.owner.cursor t.owner.slot issue c.ownerClaim =
      .ok c.ownerRing ∧
    plan t.fee.ring t.fee.mature t.fee.cursor t.fee.slot issue c.feeClaim = .ok c.feeRing ∧
    (ts.h < Q64 → c.feeClaim = 0) ∧
    c.claim ≤ g.backing ∧ c.backing + c.claim = g.backing ∧ c.claims = g.claims + c.claim ∧
    c.backing + c.claims = g.backing + g.claims ∧
    (∃ q, quoteE6FloorWide c.claim ts.pHi dec = .ok q ∧
      c.impairment + atomized q c.payable = p.gross) ∧
    nextBadDebt cl ts.h g.badDebt c.impairment = .ok c.badDebt ∧
    c.terminalTotal + p.gross = ts.total ∧
    c.reward = 0 ∧ c.finalNonce = p.finalNonce + 1 := by
  unfold finalize at h
  obtain ⟨h1, h⟩ := ite_err h
  obtain ⟨h2, h⟩ := ite_err h
  rcases e3 : RealSpec.OpenAllocation.marketFree g g.recognized with x | mf
  · rw [e3] at h; simp at h
  rw [e3] at h; simp only at h
  rcases e4 : claimTotal t.owner t.fee with x | total
  · rw [e4] at h; simp at h
  rw [e4] at h; simp only at h
  obtain ⟨h5, h⟩ := ite_err h
  obtain ⟨h6, h⟩ := ite_err h
  rcases e7 : terminalFee ts.h (p.gross * ts.h / Q64) p.minPnl p.feeBps with x | fee
  · rw [e7] at h; simp at h
  rw [e7] at h; simp only at h
  rcases e8 : payout (p.gross * ts.h / Q64) ts.pHi dec with x | claim
  · rw [e8] at h; simp at h
  rw [e8] at h; simp only at h
  rcases e9 : payout fee ts.pHi dec with x | feeClaim
  · rw [e9] at h; simp at h
  rw [e9] at h; simp only at h
  obtain ⟨h10, h⟩ := ite_err h
  obtain ⟨h11, h⟩ := ite_err h
  rcases e12 : quoteE6FloorWide claim ts.pHi dec with x | q
  · rw [e12] at h; simp at h
  rw [e12] at h; simp only at h
  obtain ⟨h13, h⟩ := ite_err h
  obtain ⟨h14, h⟩ := ite_err h
  rcases e15 : nextBadDebt cl ts.h g.badDebt (p.gross - atomized q (p.gross * ts.h / Q64)) with
    x | bd
  · rw [e15] at h; simp at h
  rw [e15] at h; simp only at h
  obtain ⟨h16, h⟩ := ite_err h
  obtain ⟨h17, h⟩ := ite_err h
  obtain ⟨h18, h⟩ := ite_err h
  rcases e19 : plan t.owner.ring t.owner.mature t.owner.cursor t.owner.slot issue
      (claim - feeClaim) with x | orr
  · rw [e19] at h; simp at h
  rw [e19] at h; simp only at h
  rcases e20 : plan t.fee.ring t.fee.mature t.fee.cursor t.fee.slot issue feeClaim with x | frr
  · rw [e20] at h; simp at h
  rw [e20] at h; simp only at h
  obtain ⟨h21, h⟩ := ite_err h
  obtain ⟨h22, h⟩ := ite_err h
  obtain ⟨h23, h⟩ := ite_err h
  obtain ⟨h24, h⟩ := ite_err h
  injection h with h
  subst h
  have hh : ts.h ≤ Q64 := by
    by_contra hc
    have hc' : Q64 < ts.h := by omega
    exact h2 (by simp [hc'])
  have hpg : p.gross * ts.h / Q64 ≤ p.gross :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64]; exact Nat.mul_le_mul (Nat.le_refl _) hh)
  have hfull : ts.h = Q64 → p.gross * ts.h / Q64 = p.gross := by
    intro he
    rw [he]
    exact Nat.mul_div_cancel _ (by unfold Q64; exact Nat.two_pow_pos 64)
  have hfee : ts.h < Q64 → feeClaim = 0 := by
    intro hl
    by_contra hf
    apply h11
    simp [claimExceeds, hl, hf]
  refine ⟨hh, rfl, hpg, hfull, e7, e8, e9, ?_, e19, e20, hfee, ?_, ?_, rfl, ?_, ⟨q, e12, ?_⟩,
    e15, ?_, rfl, rfl⟩
  · simp only [finalPlan]; omega
  · simp only [finalPlan]; omega
  · simp only [finalPlan]; omega
  · simp only [finalPlan]; omega
  · simp only [finalPlan]
    generalize atomized q (p.gross * ts.h / Q64) = A at h13 ⊢
    omega
  · simp only [finalPlan]; omega

variable {m : Model}

/-- `plan_terminal_finalize_vnext` returns on every input: no panic, no failed arithmetic check,
    no divergence. -/
theorem finalize_returns (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (d : Std.U8) (issue : Std.U64) (closed : Bool) :
    ∃ r, m.plan_terminal_finalize_vnext g s t p d issue closed = ok r := by
  obtain ⟨r, hr, -⟩ := h.finalize g s t p d issue closed
  exact ⟨r, hr⟩

/-- What an accepted `plan_terminal_finalize_vnext` plans (`finalize_ok`), on the accounts read
    through the model. -/
theorem finalize_accepted (h : Refines m) {g : m.Margin} {s : m.Solv} {t : m.Bucket}
    {p : m.Pos} {d : Std.U8} {issue : Std.U64} {closed : Bool} {x : m.Plan}
    (hx : m.plan_terminal_finalize_vnext g s t p d issue closed = ok (.Ok x)) :
    (m.terminal s).h ≤ Q64 ∧
    (m.plan x).payable = (m.position p).gross * (m.terminal s).h / Q64 ∧
    (m.plan x).payable ≤ (m.position p).gross ∧
    ((m.terminal s).h = Q64 → (m.plan x).payable = (m.position p).gross) ∧
    terminalFee (m.terminal s).h (m.plan x).payable (m.position p).minPnl (m.position p).feeBps =
      .ok (m.plan x).fee ∧
    payout (m.plan x).payable (m.terminal s).pHi d.val = .ok (m.plan x).claim ∧
    payout (m.plan x).fee (m.terminal s).pHi d.val = .ok (m.plan x).feeClaim ∧
    (m.plan x).ownerClaim + (m.plan x).feeClaim = (m.plan x).claim ∧
    plan (m.bucket t).owner.ring (m.bucket t).owner.mature (m.bucket t).owner.cursor
      (m.bucket t).owner.slot issue.val (m.plan x).ownerClaim = .ok (m.plan x).ownerRing ∧
    plan (m.bucket t).fee.ring (m.bucket t).fee.mature (m.bucket t).fee.cursor
      (m.bucket t).fee.slot issue.val (m.plan x).feeClaim = .ok (m.plan x).feeRing ∧
    ((m.terminal s).h < Q64 → (m.plan x).feeClaim = 0) ∧
    (m.plan x).claim ≤ (m.margin g).backing ∧
    (m.plan x).backing + (m.plan x).claim = (m.margin g).backing ∧
    (m.plan x).claims = (m.margin g).claims + (m.plan x).claim ∧
    (m.plan x).backing + (m.plan x).claims = (m.margin g).backing + (m.margin g).claims ∧
    (∃ q, quoteE6FloorWide (m.plan x).claim (m.terminal s).pHi d.val = .ok q ∧
      (m.plan x).impairment + atomized q (m.plan x).payable = (m.position p).gross) ∧
    nextBadDebt closed (m.terminal s).h (m.margin g).badDebt (m.plan x).impairment =
      .ok (m.plan x).badDebt ∧
    (m.plan x).terminalTotal + (m.position p).gross = (m.terminal s).total ∧
    (m.plan x).reward = 0 ∧ (m.plan x).finalNonce = (m.position p).finalNonce + 1 :=
  finalize_ok ((h.finalize g s t p d issue closed).ok_spec hx)

/-- A finalize whose solvency account does not name the margin's market, incarnation, collateral
    descriptor and descriptor hash is refused with `CollateralProfileMismatch` (73). -/
theorem finalize_profile (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (d : Std.U8) (issue : Std.U64) (closed : Bool) (hb : m.sameS g s = false) :
    ∃ e, m.plan_terminal_finalize_vnext g s t p d issue closed = ok (.Err e) ∧ m.code e = 73 := by
  apply (h.finalize g s t p d issue closed).spec_err
  simp [RealSpec.TerminalFinalizePlan.finalize, hb, RealSpec.OpenAllocation.PROFILE]

/-- With the binding in order, a finalize is refused with `OperationSequenceMismatch` (75) on a
    margin not `Settled`; a solvency account not `Terminal` and `ClaimsReady`, without frozen
    funding or terminal low price, with its low price above its high price, `h` above `2^64`, a
    position obligation or an open positive liability left; a bucket with allocated atoms or an
    open position; a position not `Collected`, with a size, an entry price, an entry notional, a
    pnl remainder, a funding checkpoint or remainder, allocated atoms, a trading session, an
    authorization lane, a lane sequence or a lane id left, or a gross credit above the terminal
    positive total. -/
theorem finalize_sequence (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (d : Std.U8) (issue : Std.U64) (closed : Bool) (hS : m.sameS g s = true)
    (hq : m.settled g = false ∨ (m.terminal s).terminal = false ∨ (m.terminal s).ready = false ∨
      (m.terminal s).frozenSlot = 0 ∨ (m.terminal s).pLo = 0 ∨
      (m.terminal s).pHi < (m.terminal s).pLo ∨ Q64 < (m.terminal s).h ∨
      (m.terminal s).obligations ≠ 0 ∨ (m.terminal s).openUpper ≠ 0 ∨
      (m.bucket t).allocated ≠ 0 ∨ (m.bucket t).count ≠ 0 ∨ (m.position p).collected = false ∨
      (m.position p).size ≠ 0 ∨ (m.position p).entryPrice ≠ 0 ∨ (m.position p).notional ≠ 0 ∨
      (m.position p).pnlRemainder ≠ 0 ∨ (m.position p).fundingCheckpoint ≠ 0 ∨
      (m.position p).fundingRemainder ≠ 0 ∨ (m.position p).allocated ≠ 0 ∨
      (m.position p).noSession = false ∨ (m.position p).noLane = false ∨
      (m.position p).laneSeq ≠ 0 ∨ (m.position p).laneId ≠ 0 ∨
      (m.terminal s).total < (m.position p).gross) :
    ∃ e, m.plan_terminal_finalize_vnext g s t p d issue closed = ok (.Err e) ∧ m.code e = 75 := by
  apply (h.finalize g s t p d issue closed).spec_err
  simp only [RealSpec.TerminalFinalizePlan.finalize, hS, Bool.true_eq_false, ↓reduceIte, if_pos hq]
  rfl

end Headline.TerminalFinalizePlan
