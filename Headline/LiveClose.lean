/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.LiveClose

/-!
# Headline theorems on the live close planners `plan_live_close` and `plan_live_close_full`

Headline theorems on the extracted live close planners `plan_live_close` and
`plan_live_close_full`, from `Interface.LiveClose` and the specification of
`Spec/LiveClose.lean`.

Rust source: `accounting/close.rs` under `programs/engine/src` at commit f1d121a7, as
`Interface.LiveClose` gives it.

The theorems take the `Refines` statements of `Interface.LiveClose` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.LiveClose
open Interface.LiveClose
open RealSpec.LiveClose
open RealSpec.LiveLiability (Cand)
open RealSpec.OpenAllocation (Margin)

/-- A refusal branch is not the answer: `if P then .error n else b = .ok c` means `¬P` and
    `b = .ok c`. -/
theorem ite_err {α ε : Type} {P : Prop} [Decidable P] {n : ε} {b : Except ε α} {c : α}
    (h : (if P then Except.error n else b) = .ok c) : ¬P ∧ b = .ok c := by
  by_cases hP : P
  · rw [if_pos hP] at h; cases h
  · rw [if_neg hP] at h; exact ⟨hP, h⟩

/-- What an accepted close plans, by the specification: the owner's claim and the fee claim make
    up the gross claim, which is the gross credit paid in atoms at the high price (rounded down),
    the fee claim the fee paid likewise, the fee the locked rate on a gross credit of at least the
    locked minimum pnl; the gross claim is at most the backing after the debit and is added to the
    claims payable; the atoms of the margin's backing, the claims payable and the bucket's free
    atoms after the plan are those before plus the position's allocation (the allocation is
    released, the debit moves atoms from the bucket to the backing); the allocated total drops by
    the position's allocation; the debit is at most the bucket's free atoms plus the allocation;
    the position is finalized at the next nonce with no beneficiary reward. -/
theorem close_ok {g : Margin} {cl : Bool} {s : Solvency} {t : RealSpec.LiveClose.Bucket}
    {p : Position} {sS sT sP sSP : Bool} {vault : Nat} {delta : Int} {price : Nat} {index : Int}
    {pLo pHi dec iss exp : Nat} {o : Option Cand} {c : Close}
    (h : close g cl s t p sS sT sP sSP vault delta price index pLo pHi dec iss exp o = .ok c) :
    c.ownerClaim + c.feeClaim = c.grossClaim ∧
    payout c.gross pHi dec = .ok c.grossClaim ∧
    payout c.fee pHi dec = .ok c.feeClaim ∧
    feeQuote c.gross p.minPnl p.pos.feeBps = .ok c.fee ∧
    c.grossClaim ≤ g.backing + c.debited ∧
    c.claims = g.claims + c.grossClaim ∧
    c.backing + c.claims + c.free = g.backing + g.claims + t.free + p.allocated ∧
    c.alloc + p.allocated = g.alloc ∧
    c.debited ≤ t.free + p.allocated ∧
    c.released ≤ p.allocated ∧
    c.finalNonce = p.finalNonce + 1 ∧ c.finalized = true ∧ c.reward = 0 := by
  unfold close at h
  dsimp only at h
  obtain ⟨h1, h⟩ := ite_err h
  obtain ⟨h2, h⟩ := ite_err h
  obtain ⟨h3, h⟩ := ite_err h
  obtain ⟨h4, h⟩ := ite_err h
  rcases e5 : RealSpec.PositionShape.shape p.pos with x | ⟨⟩
  · rw [e5] at h; simp at h
  rw [e5] at h; simp only at h
  obtain ⟨h6, h⟩ := ite_err h
  rcases e7 : RealSpec.OpenAllocation.marketFree g vault with x | mf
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
  rcases e13 : ColadaEngineM.checkedPriceBounds pLo pHi with x | prices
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
  rcases e19 : liability s.solv sSP p.pos price index o with x | cnd
  · rw [e19] at h; simp at h
  rw [e19] at h; simp only at h
  obtain ⟨h20, h⟩ := ite_err h
  rcases e21 : positiveRequired s.funded.isSome cnd gross price index pHi dec
      (g.backing + debit.debitedAtoms) with x | required
  · rw [e21] at h; simp at h
  rw [e21] at h; simp only at h
  rcases e22 : feeQuote gross p.minPnl p.pos.feeBps with x | fee
  · rw [e22] at h; simp at h
  rw [e22] at h; simp only at h
  rcases e23 : payout gross pHi dec with x | grossClaim
  · rw [e23] at h; simp at h
  rw [e23] at h; simp only at h
  rcases e24 : payout fee pHi dec with x | feeClaim
  · rw [e24] at h; simp at h
  rw [e24] at h; simp only at h
  obtain ⟨h25, h⟩ := ite_err h
  obtain ⟨h26, h⟩ := ite_err h
  obtain ⟨h27, h⟩ := ite_err h
  obtain ⟨h28, h⟩ := ite_err h
  obtain ⟨h29, h⟩ := ite_err h
  obtain ⟨h30, h⟩ := ite_err h
  rcases e31 : Interface.Ring.plan t.owner.ring t.owner.mature t.owner.cursor t.owner.slot iss
      (grossClaim - feeClaim) with x | ownerRing
  · rw [e31] at h; simp at h
  rw [e31] at h; simp only at h
  rcases e32 : Interface.Ring.plan t.fee.ring t.fee.mature t.fee.cursor t.fee.slot iss feeClaim with
    x | feeRing
  · rw [e32] at h; simp at h
  rw [e32] at h; simp only at h
  obtain ⟨h33, h⟩ := ite_err h
  obtain ⟨h34, h⟩ := ite_err h
  obtain ⟨h35, h⟩ := ite_err h
  obtain ⟨h36, h⟩ := ite_err h
  obtain ⟨h37, h⟩ := ite_err h
  injection h with h
  subst h
  simp only [closePlan]
  refine ⟨by omega, by assumption, by assumption, by assumption, by omega, by trivial, by omega,
    by omega, by omega, by omega, by trivial, by trivial, by trivial⟩

/-- `closeFull` is `close` without a candidate. -/
theorem closeFull_ok {g : Margin} {cl : Bool} {s : Solvency} {t : RealSpec.LiveClose.Bucket}
    {p : Position} {sS sT sP sSP : Bool} {vault : Nat} {delta : Int} {price : Nat} {index : Int}
    {pLo pHi dec iss exp : Nat} {c : Close}
    (h : closeFull g cl s t p sS sT sP sSP vault delta price index pLo pHi dec iss exp = .ok c) :
    close g cl s t p sS sT sP sSP vault delta price index pLo pHi dec iss exp none = .ok c := h

variable {m : Model}

/-- `plan_live_close` returns on every input: no panic, no failed arithmetic check, no
    divergence. -/
theorem close_returns (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (vault : Std.U64) (delta : Std.I128) (price : Std.U64) (index : Std.I128) (pLo pHi : Std.U128)
    (d : Std.U8) (issue expected : Std.U64) (o : Option m.Cnd) :
    ∃ r, m.plan_live_close g s t p vault delta price index pLo pHi d issue expected o = ok r := by
  obtain ⟨r, hr, -⟩ := h.close g s t p vault delta price index pLo pHi d issue expected o
  exact ⟨r, hr⟩

/-- `plan_live_close_full` returns on every input. -/
theorem close_full_returns (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (vault : Std.U64) (delta : Std.I128) (price : Std.U64) (index : Std.I128) (pLo pHi : Std.U128)
    (d : Std.U8) (issue expected : Std.U64) :
    ∃ r, m.plan_live_close_full g s t p vault delta price index pLo pHi d issue expected =
        ok r := by
  obtain ⟨r, hr, -⟩ := h.close_full g s t p vault delta price index pLo pHi d issue expected
  exact ⟨r, hr⟩

/-- What an accepted `plan_live_close` plans (`close_ok`), on the accounts read through the
    model. -/
theorem close_accepted (h : Refines m) {g : m.Margin} {s : m.Solv} {t : m.Bucket} {p : m.Pos}
    {vault : Std.U64} {delta : Std.I128} {price : Std.U64} {index : Std.I128} {pLo pHi : Std.U128}
    {d : Std.U8} {issue expected : Std.U64} {o : Option m.Cnd} {x : m.Dec}
    (hx : m.plan_live_close g s t p vault delta price index pLo pHi d issue expected o =
      ok (.Ok x)) :
    (m.plan x).ownerClaim + (m.plan x).feeClaim = (m.plan x).grossClaim ∧
    payout (m.plan x).gross pHi.val d.val = .ok (m.plan x).grossClaim ∧
    payout (m.plan x).fee pHi.val d.val = .ok (m.plan x).feeClaim ∧
    feeQuote (m.plan x).gross (m.position p).minPnl (m.position p).pos.feeBps =
      .ok (m.plan x).fee ∧
    (m.plan x).grossClaim ≤ (m.margin g).backing + (m.plan x).debited ∧
    (m.plan x).claims = (m.margin g).claims + (m.plan x).grossClaim ∧
    (m.plan x).backing + (m.plan x).claims + (m.plan x).free =
      (m.margin g).backing + (m.margin g).claims + (m.bucket t).free + (m.position p).allocated ∧
    (m.plan x).alloc + (m.position p).allocated = (m.margin g).alloc ∧
    (m.plan x).debited ≤ (m.bucket t).free + (m.position p).allocated ∧
    (m.plan x).released ≤ (m.position p).allocated ∧
    (m.plan x).finalNonce = (m.position p).finalNonce + 1 ∧ (m.plan x).finalized = true ∧
    (m.plan x).reward = 0 :=
  close_ok ((h.close g s t p vault delta price index pLo pHi d issue expected o).ok_spec hx)

/-- What an accepted `plan_live_close_full` plans (`close_ok`). -/
theorem close_full_accepted (h : Refines m) {g : m.Margin} {s : m.Solv} {t : m.Bucket}
    {p : m.Pos} {vault : Std.U64} {delta : Std.I128} {price : Std.U64} {index : Std.I128}
    {pLo pHi : Std.U128} {d : Std.U8} {issue expected : Std.U64} {x : m.Dec}
    (hx : m.plan_live_close_full g s t p vault delta price index pLo pHi d issue expected =
      ok (.Ok x)) :
    (m.plan x).ownerClaim + (m.plan x).feeClaim = (m.plan x).grossClaim ∧
    payout (m.plan x).gross pHi.val d.val = .ok (m.plan x).grossClaim ∧
    payout (m.plan x).fee pHi.val d.val = .ok (m.plan x).feeClaim ∧
    feeQuote (m.plan x).gross (m.position p).minPnl (m.position p).pos.feeBps =
      .ok (m.plan x).fee ∧
    (m.plan x).grossClaim ≤ (m.margin g).backing + (m.plan x).debited ∧
    (m.plan x).claims = (m.margin g).claims + (m.plan x).grossClaim ∧
    (m.plan x).backing + (m.plan x).claims + (m.plan x).free =
      (m.margin g).backing + (m.margin g).claims + (m.bucket t).free + (m.position p).allocated ∧
    (m.plan x).alloc + (m.position p).allocated = (m.margin g).alloc ∧
    (m.plan x).debited ≤ (m.bucket t).free + (m.position p).allocated ∧
    (m.plan x).released ≤ (m.position p).allocated ∧
    (m.plan x).finalNonce = (m.position p).finalNonce + 1 ∧ (m.plan x).finalized = true ∧
    (m.plan x).reward = 0 :=
  close_ok (closeFull_ok ((h.close_full g s t p vault delta price index pLo pHi d issue
    expected).ok_spec hx))

/-- A close whose solvency account, bucket or position does not name the margin's market,
    incarnation, collateral descriptor and descriptor hash is refused with
    `CollateralProfileMismatch` (73). -/
theorem close_profile (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (vault : Std.U64) (delta : Std.I128) (price : Std.U64) (index : Std.I128) (pLo pHi : Std.U128)
    (d : Std.U8) (issue expected : Std.U64) (o : Option m.Cnd)
    (hb : m.sameS g s = false ∨ m.sameT g t = false ∨ m.sameP g p = false) :
    ∃ e, m.plan_live_close g s t p vault delta price index pLo pHi d issue expected o =
      ok (.Err e) ∧ m.code e = 73 := by
  apply (h.close g s t p vault delta price index pLo pHi d issue expected o).spec_err
  rcases hb with hb | hb | hb <;>
    simp [RealSpec.LiveClose.close, hb, RealSpec.OpenAllocation.PROFILE]

/-- With the bindings in order, a close on a margin whose lifecycle is not `Active`,
    `CloseOnly` or `SafetyOnly`, a solvency account not live or not in the `Inactive` terminal
    phase, a bucket without exactly one open unsettled position, or a position not at the expected
    final nonce, is refused with `OperationSequenceMismatch` (75). -/
theorem close_sequence (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (vault : Std.U64) (delta : Std.I128) (price : Std.U64) (index : Std.I128) (pLo pHi : Std.U128)
    (d : Std.U8) (issue expected : Std.U64) (o : Option m.Cnd)
    (hS : m.sameS g s = true) (hT : m.sameT g t = true) (hP : m.sameP g p = true)
    (hq : m.closable g = false ∨ (m.solvency s).live = false ∨ (m.solvency s).inactive = false ∨
      (m.bucket t).count ≠ 1 ∨ (m.position p).finalNonce ≠ expected.val) :
    ∃ e, m.plan_live_close g s t p vault delta price index pLo pHi d issue expected o =
      ok (.Err e) ∧ m.code e = 75 := by
  apply (h.close g s t p vault delta price index pLo pHi d issue expected o).spec_err
  simp only [RealSpec.LiveClose.close, hS, hT, hP, Bool.true_eq_false, ↓reduceIte, if_pos hq]
  rfl

end Headline.LiveClose
