/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.EmptyLiveBook

/-!
# Headline theorems on the extracted `empty_live_book`

Headline theorems on the extracted `empty_live_book` (solvency.rs:433 at the program's release
tree 5b65de6c), from `Interface.EmptyLiveBook`.

The theorems take the `Refines` statements of `Interface.EmptyLiveBook` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.EmptyLiveBook
open Interface.EmptyLiveBook RealSpec.EmptyLiveBook

variable {m : Model}

/-- `empty_live_book` answers on every account: it does not panic. -/
theorem returns (h : Refines m) (s : m.S) : ∃ b, m.empty_live_book s = ok b :=
  ⟨_, h.empty_live_book s⟩

/-- `empty_live_book` answers `true` exactly on a Live book without funded loss allowance and
    without position obligation. -/
theorem true_iff (h : Refines m) (s : m.S) :
    m.empty_live_book s = ok true ↔
      (m.solv s).funded = none ∧ (m.solv s).agg.count = 0 ∧ (m.solv s).live = true := by
  rw [h.empty_live_book s, emptyLiveBook]
  constructor
  · intro e
    exact of_decide_eq_true (Result.ok_injective e)
  · intro e
    rw [decide_eq_true e]

end Headline.EmptyLiveBook
