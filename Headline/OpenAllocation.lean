/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OpenAllocation

/-!
# Headline theorems on the extracted `candidate_open_allocation`

Headline theorems on the extracted `candidate_open_allocation`, from `Interface.OpenAllocation`
and the specification of `Spec/OpenAllocation.lean`: an allocation never exceeds the free atoms
of the bucket or of the market; the atoms it allocates leave the bucket's free atoms and the
market's free atoms; the margin and the bucket keep every other field.

Rust source: `accounting/position.rs` and `accounting/mod.rs` under `programs/engine/src` at commit
d8a4d29f, as `Interface.OpenAllocation` gives it.

The theorems take the `Refines` statements of `Interface.OpenAllocation` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OpenAllocation
open Interface.OpenAllocation RealSpec.OpenAllocation

variable {m : Model}

/-- An allocation never exceeds the free atoms: when `candidate_open_allocation` returns a
    candidate, the margin and the bucket name the same market, which is `Active` without bad
    debt; the bucket had no allocated atoms and no open unsettled position; and the atoms
    allocated to the position are the `a` asked, at least 1, at most the bucket's free atoms and
    at most the market's free atoms (`validate_vault_ledger` at the same vault balance). -/
theorem allocation_within_free (hm : Refines m) {g : m.G} {t : m.T} {vault a : Std.U64}
    {c : m.C} (h : m.candidate_open_allocation g t vault a = ok (.Ok c)) :
    ∃ f, marketFree (m.rdG g) vault.val = .ok f ∧ m.same g t = true ∧
      (m.rdG g).active = true ∧ (m.rdG g).badDebt = 0 ∧ (m.rdT t).allocated = 0 ∧
      (m.rdT t).count = 0 ∧ (m.atoms c).val = a.val ∧ 0 < a.val ∧ a.val ≤ (m.rdT t).free ∧
      a.val ≤ f := by
  have hs := (hm.open_allocation g t vault a).ok_spec h
  unfold Model.rdC at hs
  obtain ⟨f, hf, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := openAllocation_ok hs
  exact ⟨f, hf, h1, h2, h3, h4, h5, h9, h6, h7, h8⟩

/-- The atoms allocated leave the bucket's free atoms: after a successful allocation of `a`
    atoms, the bucket has `a` fewer free atoms, `a` allocated atoms, one open unsettled position
    and the next revision, so its free and allocated atoms still sum to its free atoms before; the
    margin has `a` more allocated user atoms and the next revision, and every other field of the
    margin and of the bucket is unchanged. -/
theorem allocation_moves_atoms (hm : Refines m) {g : m.G} {t : m.T} {vault a : Std.U64}
    {c : m.C} (h : m.candidate_open_allocation g t vault a = ok (.Ok c)) :
    (m.rdT (m.bucket c)).free = (m.rdT t).free - a.val ∧ (m.rdT (m.bucket c)).allocated = a.val ∧
      (m.rdT (m.bucket c)).free + (m.rdT (m.bucket c)).allocated = (m.rdT t).free ∧
      (m.rdT (m.bucket c)).count = 1 ∧ (m.rdT (m.bucket c)).rev = (m.rdT t).rev + 1 ∧
      m.rdG (m.margin c) =
        { m.rdG g with
          alloc := (m.rdG g).alloc + a.val, rev := (m.rdG g).rev + 1 } ∧
      m.idG (m.margin c) = m.idG g ∧ m.idT (m.bucket c) = m.idT t := by
  have hs := (hm.open_allocation g t vault a).ok_spec h
  unfold Model.rdC at hs
  obtain ⟨-, -, -, -, -, -, -, -, h7, -, -, h10, h11, h12, h13, h14⟩ := openAllocation_ok hs
  obtain ⟨k1, k2⟩ := hm.keeps g t vault a c h
  refine ⟨h10, h11, ?_, h12, h13, h14, k1, k2⟩
  omega

/-- The market's free atoms after a successful allocation of `a` atoms, at the same vault
    balance, are its free atoms before minus `a`. -/
theorem market_free_after (hm : Refines m) {g : m.G} {t : m.T} {vault a : Std.U64}
    {c : m.C} (h : m.candidate_open_allocation g t vault a = ok (.Ok c)) :
    ∃ f, marketFree (m.rdG g) vault.val = .ok f ∧
      marketFree (m.rdG (m.margin c)) vault.val = .ok (f - a.val) := by
  have hs := (hm.open_allocation g t vault a).ok_spec h
  unfold Model.rdC at hs
  have hv : vault.val ≤ U64_MAX := by
    have hb := vault.hBounds
    unfold U64_MAX
    simp only [UScalarTy.numBits] at hb
    omega
  exact marketFree_after hv hs

end Headline.OpenAllocation
