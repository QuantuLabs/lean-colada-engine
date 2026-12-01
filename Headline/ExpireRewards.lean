/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.ExpireRewards

/-!
# Headline theorems on the extracted `candidate_expire_settler_rewards`

Headline theorems on the extracted `candidate_expire_settler_rewards`, from
`Interface.ExpireRewards` and the specification of `Spec/ExpireRewards.lean`: an expiry never
pays the creator more than the pending settler rewards.

Rust source: `accounting/liquidation.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.ExpireRewards` gives it.

The theorems take the `Refines` statements of `Interface.ExpireRewards` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.ExpireRewards
open Interface.ExpireRewards RealSpec.ExpireRewards

variable {m : Model}

/-- An expiry never pays more than the pending rewards: when the margin encoder returns on every
    margin and the conversion returns, a candidate the expiry returns was made on the margin's own
    market, once the market was settled and the solvency account terminal and collecting with its
    funding not frozen; its creator surplus is at most the pending settler reward atoms; the rest
    of them (the backing delta) moves from the payable claim atoms to the backing atoms; no settler
    reward atoms stay pending; the free atoms of the market do not change; and every other field
    of the margin is kept. -/
theorem expiry_within_pending (hm : Refines m) (hE : ∀ x, ∃ y, m.encode x = ok y) {g : m.G}
    {s : m.S} {d : Std.U8} {closed : Bool}
    {r : core.result.Result (Array Std.U64 4#usize) m.Mth}
    (hD : m.debit (u256Of (m.quote s)) (m.pLo s) d = ok r) {c : m.C}
    (h : m.candidate_expire_settler_rewards g s d closed = ok (.Ok c)) :
    m.same g s = true ∧ m.ready g s = true ∧ (m.surplus c).val ≤ (m.rdG g).pending ∧
      (m.rdG (m.margin c)).backing = (m.rdG g).backing + ((m.rdG g).pending - (m.surplus c).val) ∧
      (m.rdG (m.margin c)).claims + ((m.rdG g).pending - (m.surplus c).val) = (m.rdG g).claims ∧
      (m.rdG (m.margin c)).pending = 0 ∧ free (m.rdG (m.margin c)) = free (m.rdG g) ∧
      m.idG (m.margin c) = m.idG g := by
  have hs := (hm.expire g s d closed r hE hD).ok_spec h
  unfold Model.rdC at hs
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, -⟩ := expire_ok hs
  exact ⟨h1, h2, h4, h5, h6, h7, h8, hm.keeps g s d closed r c hE hD h⟩

/-- Without pending settler rewards, a candidate the expiry returns has the margin's fields and
    no creator surplus. -/
theorem expiry_without_pending (hm : Refines m) (hE : ∀ x, ∃ y, m.encode x = ok y) {g : m.G}
    {s : m.S} {d : Std.U8} {closed : Bool}
    {r : core.result.Result (Array Std.U64 4#usize) m.Mth}
    (hD : m.debit (u256Of (m.quote s)) (m.pLo s) d = ok r) {c : m.C}
    (h : m.candidate_expire_settler_rewards g s d closed = ok (.Ok c))
    (hp : (m.rdG g).pending = 0) :
    m.rdG (m.margin c) = m.rdG g ∧ (m.surplus c).val = 0 := by
  have hs := (hm.expire g s d closed r hE hD).ok_spec h
  unfold Model.rdC at hs
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := expire_ok hs
  exact h9 hp

end Headline.ExpireRewards
