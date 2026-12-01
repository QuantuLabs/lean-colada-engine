/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.TerminalCollect
public import Headline.LiveClose

/-!
# Headline theorems on the extracted terminal collect planner `plan_terminal_collect_vnext`

Headline theorems on the extracted terminal collect planner `plan_terminal_collect_vnext`, from
`Interface.TerminalCollect` and the specification of `Spec/TerminalCollect.lean`.

Rust source: `accounting/terminal.rs` under `programs/engine/src` at commit f1d121a7, as
`Interface.TerminalCollect` gives it.

The theorems take the `Refines` statements of `Interface.TerminalCollect` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.TerminalCollect
open Interface.TerminalCollect
open RealSpec.LiveClose
open RealSpec.TerminalCollect
open RealSpec.OpenAllocation (Margin)
open Headline.LiveClose (ite_err)

/-- What an accepted collect plans, by the specification: the loss and the gross credit are those
    of the owner's delta, the gross credit is added to the terminal positive total and nothing is
    paid (the claims payable are unchanged, no beneficiary reward); the backing gains the debited
    atoms and the bad debt the uncovered loss; the atoms of the margin's backing and of the
    bucket's free atoms after the plan are those before plus the position's allocation (the
    allocation is released, the debit moves atoms from the owner to the backing); the allocated
    total drops by the position's allocation; the debit is at most the bucket's free atoms plus the
    allocation; the position moves to its next terminal nonce. -/
theorem collect_ok {g : Margin} {st : Bool} {s : Solvency} {ts : Terminal}
    {t : RealSpec.LiveClose.Bucket} {p : Position} {tp : TPos} {sS sT sP sSP : Bool} {delta : Int}
    {price dec : Nat} {c : Collect}
    (h : collect g st s ts t p tp sS sT sP sSP delta price dec = .ok c) :
    lossGross delta = .ok (c.loss, c.gross) ∧
    c.terminalTotal = ts.total + c.gross ∧
    c.claims = g.claims ∧ c.reward = 0 ∧
    c.backing = g.backing + c.debited ∧
    c.badDebt = g.badDebt + c.uncovered ∧
    c.backing + c.free = g.backing + t.free + p.allocated ∧
    c.alloc + p.allocated = g.alloc ∧
    c.debited ≤ t.free + p.allocated ∧
    c.released ≤ p.allocated ∧
    c.terminalNonce = tp.terminalNonce + 1 := by
  unfold collect at h
  dsimp only at h
  obtain ⟨h1, h⟩ := ite_err h
  obtain ⟨h2, h⟩ := ite_err h
  obtain ⟨h3, h⟩ := ite_err h
  obtain ⟨h4, h⟩ := ite_err h
  rcases e5 : RealSpec.PositionShape.shape p.pos with x | ⟨⟩
  · rw [e5] at h; simp at h
  rw [e5] at h; simp only at h
  obtain ⟨h6, h⟩ := ite_err h
  rcases e7 : RealSpec.OpenAllocation.marketFree g g.recognized with x | mf
  · rw [e7] at h; simp at h
  rw [e7] at h; simp only at h
  obtain ⟨h8, h⟩ := ite_err h
  rcases e9 : claimTotal t.owner t.fee with x | total
  · rw [e9] at h; simp at h
  rw [e9] at h; simp only at h
  obtain ⟨h10, h⟩ := ite_err h
  rcases e11 : lossGross delta with x | ⟨loss, gross⟩
  · rw [e11] at h; simp at h
  rw [e11] at h; simp only at h
  rcases e12 : RealSpec.SolvencyClose.spend s.funded p.allocated p.pos.notional loss gross with
    _ | funded
  · rw [e12] at h; simp at h
  rw [e12] at h; simp only at h
  rcases e13 : ColadaEngineM.checkedPriceBounds ts.obsLo ts.obsHi with x | prices
  · rw [e13] at h; simp at h
  rw [e13] at h; simp only at h
  obtain ⟨h14, h⟩ := ite_err h
  obtain ⟨h15, h⟩ := ite_err h
  rcases e16 : RealSpec.ConvertWide.finalDebitPartition loss prices dec (p.allocated + t.free) with
    x | debit
  · rw [e16] at h; simp at h
  rw [e16] at h; simp only at h
  obtain ⟨h17, h⟩ := ite_err h
  obtain ⟨h18, h⟩ := ite_err h
  rcases e19 : RealSpec.LiveLiability.remove s.solv sSP p.pos price ts.index with x | cnd
  · rw [e19] at h; simp at h
  rw [e19] at h; simp only at h
  obtain ⟨h20, h⟩ := ite_err h
  obtain ⟨h21, h⟩ := ite_err h
  obtain ⟨h22, h⟩ := ite_err h
  obtain ⟨h23, h⟩ := ite_err h
  obtain ⟨h24, h⟩ := ite_err h
  obtain ⟨h25, h⟩ := ite_err h
  obtain ⟨h26, h⟩ := ite_err h
  obtain ⟨h27, h⟩ := ite_err h
  obtain ⟨h28, h⟩ := ite_err h
  obtain ⟨h29, h⟩ := ite_err h
  obtain ⟨h30, h⟩ := ite_err h
  injection h with h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp only [collectPlan]; omega,
    by simp only [collectPlan]; omega, by simp only [collectPlan]; omega,
    by simp only [collectPlan]; omega, rfl⟩

variable {m : Model}

/-- `plan_terminal_collect_vnext` returns on every input: no panic, no failed arithmetic check,
    no divergence. -/
theorem collect_returns (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (delta : Std.I128) (price : Std.U64) (d : Std.U8) :
    ∃ r, m.plan_terminal_collect_vnext g s t p delta price d = ok r := by
  obtain ⟨r, hr, -⟩ := h.collect g s t p delta price d
  exact ⟨r, hr⟩

/-- What an accepted `plan_terminal_collect_vnext` plans (`collect_ok`), on the accounts read
    through the model. -/
theorem collect_accepted (h : Refines m) {g : m.Margin} {s : m.Solv} {t : m.Bucket} {p : m.Pos}
    {delta : Std.I128} {price : Std.U64} {d : Std.U8} {x : m.Plan}
    (hx : m.plan_terminal_collect_vnext g s t p delta price d = ok (.Ok x)) :
    lossGross delta.val = .ok ((m.plan x).loss, (m.plan x).gross) ∧
    (m.plan x).terminalTotal = (m.terminal s).total + (m.plan x).gross ∧
    (m.plan x).claims = (m.margin g).claims ∧ (m.plan x).reward = 0 ∧
    (m.plan x).backing = (m.margin g).backing + (m.plan x).debited ∧
    (m.plan x).badDebt = (m.margin g).badDebt + (m.plan x).uncovered ∧
    (m.plan x).backing + (m.plan x).free =
      (m.margin g).backing + (m.bucket t).free + (m.position p).allocated ∧
    (m.plan x).alloc + (m.position p).allocated = (m.margin g).alloc ∧
    (m.plan x).debited ≤ (m.bucket t).free + (m.position p).allocated ∧
    (m.plan x).released ≤ (m.position p).allocated ∧
    (m.plan x).terminalNonce = (m.tpos p).terminalNonce + 1 :=
  collect_ok ((h.collect g s t p delta price d).ok_spec hx)

/-- A collect whose solvency account, bucket or position does not name the margin's market,
    incarnation, collateral descriptor and descriptor hash is refused with
    `CollateralProfileMismatch` (73). -/
theorem collect_profile (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (delta : Std.I128) (price : Std.U64) (d : Std.U8)
    (hb : m.sameS g s = false ∨ m.sameT g t = false ∨ m.sameP g p = false) :
    ∃ e, m.plan_terminal_collect_vnext g s t p delta price d = ok (.Err e) ∧ m.code e = 73 := by
  apply (h.collect g s t p delta price d).spec_err
  rcases hb with hb | hb | hb <;>
    simp [RealSpec.TerminalCollect.collect, hb, RealSpec.OpenAllocation.PROFILE]

/-- With the bindings in order, a collect on a margin not `Settled`, a solvency account not
    `Terminal` and `Collecting` or with a terminal value already recorded (funding freeze slot,
    asset, `h`, low or high price), or a bucket without exactly one open unsettled position, is
    refused with `OperationSequenceMismatch` (75). -/
theorem collect_sequence (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (delta : Std.I128) (price : Std.U64) (d : Std.U8)
    (hS : m.sameS g s = true) (hT : m.sameT g t = true) (hP : m.sameP g p = true)
    (hq : m.settled g = false ∨ (m.terminal s).terminal = false ∨
      (m.terminal s).collecting = false ∨ (m.terminal s).frozenSlot ≠ 0 ∨
      (m.terminal s).asset ≠ 0 ∨ (m.terminal s).h ≠ 0 ∨ (m.terminal s).pLo ≠ 0 ∨
      (m.terminal s).pHi ≠ 0 ∨ (m.bucket t).count ≠ 1) :
    ∃ e, m.plan_terminal_collect_vnext g s t p delta price d = ok (.Err e) ∧ m.code e = 75 := by
  apply (h.collect g s t p delta price d).spec_err
  simp only [RealSpec.TerminalCollect.collect, hS, hT, hP, Bool.true_eq_false, ↓reduceIte,
    if_pos hq]
  rfl

end Headline.TerminalCollect
