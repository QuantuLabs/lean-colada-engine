/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.FeedOiTail

/-!
# Headline theorems on the extracted `FeedOiAccount::reserved_tail_is_zero`

Headline theorems on the extracted `FeedOiAccount::reserved_tail_is_zero` (state/feed_oi.rs:43),
from `Interface.FeedOiTail`.

The theorems take the `Refines` statements of `Interface.FeedOiTail` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.FeedOiTail
open Interface

/-- `reserved_tail_is_zero` never fails, and answers `true` exactly when the 16 reserved bytes 24 to
    39 (after the funded filled notional and the funded open count) are zero. -/
theorem ok_iff {m : FeedOiTail.Model} (h : FeedOiTail.Refines m) (f : m.FO) :
    ∃ b, m.reserved_tail_is_zero f = ok b ∧
      (b = true ↔ ∀ i, 24 ≤ i → i < 40 → (m.reserved f).val[i]!.val = 0) := by
  refine ⟨_, h.tail f, ?_⟩
  have hl : ((m.reserved f).val.map (·.val)).length = 40 := by simp
  rw [Spec.FeedOiTail.tailIsZero_iff _ hl]
  refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun hi => ?_
  have hi' : i < (m.reserved f).val.length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi'),
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  simp

/-- A feed account with a nonzero byte among the reserved bytes 24 to 39 is answered `false`. -/
theorem nonzero_false {m : FeedOiTail.Model} (h : FeedOiTail.Refines m) (f : m.FO) (i : Nat)
    (h1 : 24 ≤ i) (h2 : i < 40) (hb : (m.reserved f).val[i]!.val ≠ 0) :
    m.reserved_tail_is_zero f = ok false := by
  obtain ⟨b, hb', hiff⟩ := ok_iff h f
  rw [hb']
  cases b
  · rfl
  · exact absurd (hiff.1 rfl i h1 h2) hb

end Headline.FeedOiTail
