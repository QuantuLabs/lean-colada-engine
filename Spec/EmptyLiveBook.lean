/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.LiveLiability

/-!
# Hand specification of `accounting::solvency::empty_live_book`

Hand specification of `accounting::solvency::empty_live_book` (solvency.rs:433 at the program's
release tree 5b65de6c, engine tree 35112c97), the check `aggregate_from_solvency` (:412) makes on
a solvency account without side aggregates: the account is a Live book without funded loss
allowance and without position. On the fields `Spec/LiveLiability.lean` reads; nothing here is
extracted.

A hand-written model: `Interface.EmptyLiveBook` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.EmptyLiveBook
open RealSpec.LiveLiability (Solv Cand Side fromSolvency)

/-- `empty_live_book`: no funded loss allowance, no position obligation, and a live runtime
    status. -/
def emptyLiveBook (s : Solv) : Bool :=
  decide (s.funded = none ∧ s.agg.count = 0 ∧ s.live = true)

/-- `fromSolvency` (the specification of `aggregate_from_solvency`) through `emptyLiveBook`: an
    accepted candidate keeps the account's side aggregates, or, when it has none, takes zero side
    aggregates exactly when the account is an empty Live book. -/
theorem fromSolvency_side {s : Solv} {c : Cand} (h : fromSolvency s = .ok c) :
    c.side = match s.side with
      | some t => some t
      | none => if emptyLiveBook s = true then some ⟨0, 0, 0⟩ else none := by
  unfold fromSolvency at h
  split at h
  · cases h
  · cases h
    cases s.side <;> simp [emptyLiveBook]

end RealSpec.EmptyLiveBook
