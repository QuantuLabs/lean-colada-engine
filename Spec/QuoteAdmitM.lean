/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of four position admission predicates of `quote/execution.rs` (module copy)

Hand-written specification of four position admission predicates of
`programs/engine/src/quote/execution.rs` (commit 006d4f53), on natural numbers and integers.
Nothing here is extracted.

A hand-written model: `Interface.QuoteExecution` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.QuoteAdmitM

/-- `position_lifecycle_admissible` (execution.rs:280): market and runtime status 1, and either an
    open on a parent in lifecycle mode 0 or a full close on a parent in mode at most 2; every
    other mode refused. `isOpen` and `isCloseFull` say which mode is asked. -/
def lifecycleAdmissible (isOpen isCloseFull : Bool) (market runtime parent : Nat) : Bool :=
  decide (market = 1) && (decide (runtime = 1) &&
    ((isOpen && decide (parent = 0)) || (isCloseFull && decide (parent ≤ 2))))

/-- `position_notional_admissible` (execution.rs:296): a full close always; an open when
    `minimum ≤ magnitude`, `magnitude ≤ maximum` and `magnitude ≤ cap`; every other mode
    refused. -/
def notionalAdmissible (isOpen isCloseFull : Bool) (mag lo hi cap : Nat) : Bool :=
  isCloseFull || (isOpen && (decide (lo ≤ mag) && (decide (mag ≤ hi) && decide (mag ≤ cap))))

/-- `funding_remainder_is_canonical` (execution.rs:311): a size other than 0 and `i64::MIN`, and
    a funding remainder in `[0, |size|)`. -/
def fundingRemainderCanonical (size rem : Int) : Bool :=
  decide (size ≠ 0) && (decide (size ≠ -2 ^ 63) && (decide (0 ≤ rem) && decide (rem < size.natAbs)))

/-- `observation_span_within_limit` (execution.rs:416): the two collateral input slots, and the
    ordinary slot when there is one, are at most 2 slots apart. -/
def observationSpanOk (ordinary : Option Nat) (s0 s1 : Nat) : Bool :=
  match ordinary with
  | none => decide (max s0 s1 - min s0 s1 ≤ 2)
  | some s => decide (max s (max s0 s1) - min s (min s0 s1) ≤ 2)

/-- An admitted open has a magnitude between the minimum and both the maximum and the cap. -/
theorem notionalAdmissible_open {mag lo hi cap : Nat}
    (h : notionalAdmissible true false mag lo hi cap = true) : lo ≤ mag ∧ mag ≤ hi ∧ mag ≤ cap := by
  simp only [notionalAdmissible, Bool.false_or, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- An admitted position is on an active market and runtime, and a parent in lifecycle mode at
    most 2. -/
theorem lifecycleAdmissible_true {o c : Bool} {m r p : Nat}
    (h : lifecycleAdmissible o c m r p = true) : m = 1 ∧ r = 1 ∧ p ≤ 2 := by
  simp only [lifecycleAdmissible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3 | h3⟩ := h
  · exact ⟨h1, h2, by omega⟩
  · exact ⟨h1, h2, h3.2⟩

end RealSpec.QuoteAdmitM
