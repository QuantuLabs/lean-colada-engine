/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CrossCalls

/-!
# Headline theorems on the extracted `candidate_cross_principal`

Headline theorems on the extracted `candidate_cross_principal`, `candidate_cross_decrease` and
`candidate_cross_pending_return`, from `Interface.CrossCalls`.

Rust source: `cross.rs` under `programs/engine/src` at commit d8a4d29f, as `Interface.CrossCalls`
gives it.

The theorems take the `Refines` statements of `Interface.CrossCalls` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CrossCalls
open Interface.CrossCalls

variable {m : Model}

/-- A successful withdrawal never takes more than the bucket's free atoms: the amount is at most
    the free atoms, and the bucket keeps the free atoms minus the amount. -/
theorem withdraw_within_free (h : Refines m) {b : m.Bucket} {amount s r : Std.U64}
    {nb : m.Bucket} (hx : m.principal b amount s r true = ok (.Ok nb)) :
    amount.val ≤ (m.free b).val ∧ (m.free nb).val = (m.free b).val - amount.val := by
  obtain ⟨-, -, -, -, hw, -, -⟩ := h.principal b amount s r true nb hx
  simp only [if_true] at hw
  omega

/-- A successful deposit adds exactly the amount to the free atoms, and nothing else to the
    bucket but the next sequence and the next revision. -/
theorem deposit_adds (h : Refines m) {b : m.Bucket} {amount s r : Std.U64} {nb : m.Bucket}
    (hx : m.principal b amount s r false = ok (.Ok nb)) :
    (m.free nb).val = (m.free b).val + amount.val ∧ m.keepB nb = m.keepB b := by
  obtain ⟨-, -, -, hk, hw, -, -⟩ := h.principal b amount s r false nb hx
  simp only [Bool.false_eq_true, if_false] at hw
  exact ⟨hw, hk⟩

/-- A successful decrease never raises the required margin and never sets it to zero. -/
theorem decrease_never_raises (h : Refines m) {a : m.Alloc} {er q : Std.U64} {na : m.Alloc}
    (hx : m.decrease a er q = ok (.Ok na)) :
    0 < (m.required na).val ∧ (m.required na).val ≤ (m.required a).val := by
  obtain ⟨-, h1, h2, h3, -, -⟩ := h.decrease a er q na hx
  rw [h3]
  exact ⟨Nat.pos_of_ne_zero h1, h2⟩

/-- A pending return changes only an `Active` allocation; any other allocation it accepts is
    returned as it was. -/
theorem pending_return_changes_active_only (h : Refines m) {a : m.Alloc} {er r : Std.U64}
    {na : m.Alloc} (hx : m.pendingReturn a er r = ok (.Ok na)) (hn : m.status a ≠ .Active) :
    na = a := by
  obtain ⟨-, h1 | ⟨-, -, h2⟩ | ⟨-, -, h2⟩⟩ := h.pendingReturn a er r na hx
  · exact absurd h1.1 hn
  · exact h2
  · exact h2

end Headline.CrossCalls
