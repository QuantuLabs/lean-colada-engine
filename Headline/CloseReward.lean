/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CloseReward

/-!
# Headline theorems on the extracted close rewards

Headline theorems on the extracted close rewards, from `Interface.CloseReward` and the
specification of `Spec/CloseReward.lean`.

Rust source: `accounting/liquidation.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.CloseReward` gives it.

The theorems take the `Refines` statements of `Interface.CloseReward` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CloseReward
open Interface.CloseReward RealSpec.CloseReward

variable {m : Model}

/-- An `Except` whose `mapError` is `.ok w` is `.ok w`. -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {w : α}
    (h : x.mapError f = .ok w) : x = .ok w := by
  cases x with
  | error e => cases h
  | ok v => cases h; rfl

/-- A successful claim: the reward and the margin name the same market, and the expected
    revision and paid nonce were the reward's; the payout is the liquidation atoms plus the
    settlement atoms of the margin's epoch; it is at most the payable claims and at most the
    recognized raw atoms, which are at most the vault; the payable claims, the recognized raw
    atoms and the vault each lose exactly the payout, the pending settler reward atoms exactly
    the settlement atoms paid; the reward owes nothing after it; every other field of the reward
    and of the margin is unchanged. -/
theorem claim_pays_within (h : Refines m) {r : m.R} {g : m.M} {vault ex en : Std.U64} {c : m.C}
    (hx : m.claim r g vault ex en = ok (.Ok c)) :
    m.same r g = true ∧ (m.rdR r).rev = ex.val ∧ (m.rdR r).nonce = en.val ∧
    (m.payout c).val = (m.rdR r).liq + settlePaid (m.rdR r) (m.rdM g) ∧
    (m.payout c).val ≤ (m.rdM g).payable ∧ (m.payout c).val ≤ (m.rdM g).recognized ∧
    (m.rdM g).recognized ≤ vault.val ∧
    (m.rdM (m.margin c)).payable + (m.payout c).val = (m.rdM g).payable ∧
    (m.rdM (m.margin c)).recognized + (m.payout c).val = (m.rdM g).recognized ∧
    (m.vaultAfter c).val + (m.payout c).val = vault.val ∧
    (m.rdM (m.margin c)).pending + settlePaid (m.rdR r) (m.rdM g) = (m.rdM g).pending ∧
    (m.rdR (m.reward c)).liq = 0 ∧ (m.rdR (m.reward c)).settle = 0 ∧
    m.idR (m.reward c) = m.idR r ∧ m.idM (m.margin c) = m.idM g := by
  have hs := mapError_ok ((h.claim r g vault ex en).ok_spec hx)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := claim_ok hs
  obtain ⟨k1, k2⟩ := h.claim_keeps r g vault ex en c hx
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, congrArg Reward.liq h12,
    congrArg Reward.settle h12, k1, k2⟩

set_option linter.deprecated false in
/-- A claim or a forfeit whose reward and margin name different markets, incarnations,
    collateral descriptors or descriptor hashes, or whose expected revision or paid nonce is not
    the reward's, is refused with `StateVersionMismatch` (35). -/
theorem claim_refused (h : Refines m) {r : m.R} {g : m.M} {vault ex en : Std.U64}
    (hv : m.same r g = false ∨ (m.rdR r).rev ≠ ex.val ∨ (m.rdR r).nonce ≠ en.val) :
    (∃ e, m.claim r g vault ex en = ok (.Err e) ∧ m.code e = 35) ∧
    (∃ e, m.forfeit r g vault ex en = ok (.Err e) ∧ m.code e = 35) := by
  have hc : claim (m.rdR r) (m.rdM g) (m.same r g) vault.val ex.val en.val = .error .version := by
    unfold claim; rw [if_pos hv]
  have hf : forfeit (m.rdR r) (m.rdM g) (m.same r g) vault.val ex.val en.val =
      .error .version := by
    unfold forfeit; rw [hc]
  exact ⟨(h.claim r g vault ex en).spec_err (by rw [hc]; rfl),
    (h.forfeit r g vault ex en).spec_err (by rw [hf]; rfl)⟩

/-- A successful forfeit pays nothing out of the market: the margin's payable claims and
    recognized raw atoms are unchanged; its pending settler reward atoms lose exactly the
    settlement atoms of its epoch; the reward owes nothing after it; every other field of the
    reward and of the margin is unchanged. -/
theorem forfeit_keeps_backing (h : Refines m) {r : m.R} {g : m.M} {vault ex en : Std.U64}
    {c : m.C} (hx : m.forfeit r g vault ex en = ok (.Ok c)) :
    (m.rdM (m.margin c)).payable = (m.rdM g).payable ∧
    (m.rdM (m.margin c)).recognized = (m.rdM g).recognized ∧
    (m.rdM (m.margin c)).pending + settlePaid (m.rdR r) (m.rdM g) = (m.rdM g).pending ∧
    (m.rdR (m.reward c)).liq = 0 ∧ (m.rdR (m.reward c)).settle = 0 ∧
    m.idR (m.reward c) = m.idR r ∧ m.idM (m.margin c) = m.idM g := by
  have hs := mapError_ok ((h.forfeit r g vault ex en).ok_spec hx)
  obtain ⟨h1, h2, h3, h4⟩ := forfeit_ok hs
  obtain ⟨k1, k2⟩ := h.forfeit_keeps r g vault ex en c hx
  exact ⟨h1, h2, h3, congrArg Reward.liq h4, congrArg Reward.settle h4, k1, k2⟩

/-- A successful accrual: the expected revision was the reward's; the revision grows by one and
    the paid nonce is unchanged; a liquidation accrual adds exactly `atoms` to the liquidation
    atoms and keeps the settlement atoms and epoch; a settlement accrual keeps the liquidation
    atoms, sets the epoch to `ep` and adds `atoms` to the settlement atoms of that epoch (from 0
    in a new epoch); every other field is unchanged. -/
theorem accrue_adds (h : Refines m) {r : m.R} {k : m.K} {atoms ex : Std.U64} {ep : Std.U32}
    {n : m.R} (hx : m.accrue r k atoms ex ep = ok (.Ok n)) :
    (m.rdR r).rev = ex.val ∧ (m.rdR n).rev = (m.rdR r).rev + 1 ∧
    (m.rdR n).nonce = (m.rdR r).nonce ∧
    (m.isSettle k = false → (m.rdR n).liq = (m.rdR r).liq + atoms.val ∧
      (m.rdR n).settle = (m.rdR r).settle ∧ (m.rdR n).epoch = (m.rdR r).epoch) ∧
    (m.isSettle k = true → (m.rdR n).liq = (m.rdR r).liq ∧ (m.rdR n).epoch = ep.val ∧
      (m.rdR n).settle = (if (m.rdR r).epoch = ep.val then (m.rdR r).settle else 0) + atoms.val) ∧
    m.idR n = m.idR r := by
  have hs := mapError_ok ((h.accrue r k atoms ex ep).ok_spec hx)
  obtain ⟨a1, a2, a3, a4, a5⟩ := accrue_ok hs
  exact ⟨a1, a2, a3, a4, a5, h.accrue_keeps r k atoms ex ep n hx⟩

set_option linter.deprecated false in
/-- An accrual whose expected revision is not the reward's is refused with
    `StateVersionMismatch` (35). -/
theorem accrue_refused (h : Refines m) {r : m.R} {k : m.K} {atoms ex : Std.U64} {ep : Std.U32}
    (hv : (m.rdR r).rev ≠ ex.val) :
    ∃ e, m.accrue r k atoms ex ep = ok (.Err e) ∧ m.code e = 35 := by
  apply (h.accrue r k atoms ex ep).spec_err
  unfold accrue; rw [if_pos hv]; rfl

end Headline.CloseReward
