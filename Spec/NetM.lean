/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `accounting::solvency::net_exposure_within_limit`

Hand specification of `accounting::solvency::net_exposure_within_limit` (solvency.rs:782 at the
program candidate d8a4d29f), after SPEC-NET §2.1-2.3: the lead of the trade's side after the
trade, valued at the point, against the market's net limit of the backing, on integers; nothing
here is extracted.

A hand-written model: `Interface.Net` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.NetM

/-- The lead of the trade's side after the trade, from the long base `long` and the gross base
    `gross`: the short base is `gross - long`; a buy leads by `long - short`, a sell by
    `short - long`, and the lead is 0 when that side is behind (each subtraction stops at 0). -/
def lead (buy : Bool) (long gross : Nat) : Nat :=
  if buy then long - (gross - long) else (gross - long) - long

/-- `net_exposure_within_limit`: a candidate without side aggregates is within; otherwise the trade
    is within when `lead · point · 10000 ≤ backing · limit · 2^64`, compared exactly. -/
def within (side : Option Nat) (gross : Nat) (buy : Bool) (point backing limit : Nat) : Bool :=
  match side with
  | none => true
  | some long => decide (lead buy long gross * point * 10000 ≤ backing * limit * 2 ^ 64)

/-- With side aggregates, a trade is refused exactly when its lead valued at the point passes the
    limit: `backing · limit · 2^64 < lead · point · 10000`. -/
theorem within_false_iff {long gross point backing limit : Nat} {buy : Bool} :
    within (some long) gross buy point backing limit = false ↔
      backing * limit * 2 ^ 64 < lead buy long gross * point * 10000 := by
  simp [within, Nat.not_le]

/-- A trade whose side is not ahead after it (lead 0) is within, whatever the limit. -/
theorem within_of_lead_zero {long gross point backing limit : Nat} {buy : Bool}
    (h : lead buy long gross = 0) : within (some long) gross buy point backing limit = true := by
  simp [within, h]

/-- A larger backing and a larger limit keep a trade within. -/
theorem within_mono {long gross point backing limit backing' limit' : Nat} {buy : Bool}
    (hb : backing ≤ backing') (hl : limit ≤ limit')
    (h : within (some long) gross buy point backing limit = true) :
    within (some long) gross buy point backing' limit' = true := by
  simp only [within, decide_eq_true_eq] at h ⊢
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hl))

/-- A buy and a sell on the same aggregates do not both lead: one of the two leads is 0. -/
theorem lead_one_side (long gross : Nat) : lead true long gross = 0 ∨
    lead false long gross = 0 := by
  have h1 : lead true long gross = long - (gross - long) := rfl
  have h2 : lead false long gross = (gross - long) - long := rfl
  rw [h1, h2]
  omega

end RealSpec.NetM
