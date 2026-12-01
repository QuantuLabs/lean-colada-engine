/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SolvencyClose

/-!
# Headline theorems on `spend_funded_loss` and `apply_live_close_full_solvency_plan`

Headline theorems on the extracted `spend_funded_loss` and `apply_live_close_full_solvency_plan`,
from `Interface.SolvencyClose` and the specification of `Spec/SolvencyClose.lean`.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.SolvencyClose` gives it.

The theorems take the `Refines` statements of `Interface.SolvencyClose` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.deprecated false

namespace Headline.SolvencyClose
open Interface.SolvencyClose RealSpec.SolvencyClose

variable {m : Model}

/-- A market without a funded loss gets none back. -/
theorem spend_without_funded (h : Refines m) {s : m.S} (p : m.Pos) (loss gross : Std.U64)
    (hs : m.funded s = none) : m.spend_funded_loss s p loss gross = ok (.Ok none) := by
  obtain ⟨v, hv, hvw⟩ := (h.spend s p loss gross).spec_ok (w := none) (by rw [hs]; rfl)
  cases v with
  | none => exact hv
  | some x => cases hvw

/-- On a market with a funded loss, a call is refused with `ExecutionBoundsExceeded` (36) exactly
    when the loss is above the position's allocated atoms, the gross credit above its entry
    notional or above the remaining allowance, or the spent total plus the gross credit passes
    `2^128 − 1`: the remaining allowance never goes below 0. -/
theorem spend_refused_iff (h : Refines m) {s : m.S} {x : m.FL} (p : m.Pos) (loss gross : Std.U64)
    (hs : m.funded s = some x) :
    (∃ e, m.spend_funded_loss s p loss gross = ok (.Err e) ∧ m.code e = 36) ↔
      ((m.allocated p).val < loss.val ∨ (m.entry p).val < gross.val ∨
        (m.remaining x).val < gross.val ∨ U128_MAX < (m.spent x).val + gross.val) := by
  have hr := h.spend s p loss gross
  rw [hs] at hr
  constructor
  · rintro ⟨e, he, hc⟩
    have := hr.err_spec he
    rw [hc] at this
    cases hq : spend (some ((m.remaining x).val, (m.spent x).val)) (m.allocated p).val
        (m.entry p).val loss.val gross.val with
    | none => exact (RealSpec.SolvencyClose.spend_refused_iff _ _ _ _ _ _).mp hq
    | some v => simp only [Option.map, Model.rdFL, hq, optE] at this; cases this
  · intro hc
    exact hr.spec_err (by
      simp only [Option.map, Model.rdFL, (RealSpec.SolvencyClose.spend_refused_iff _ _ _ _ _ _).mpr hc, optE])

/-- An accepted call on a market with a funded loss: the gross credit was at most the remaining
    allowance and the entry notional, and the loss at most the allocated atoms; the remaining
    allowance after it is the allowance before minus the gross credit plus the loss, capped at
    `2^64 − 1`, and the spent total grows by exactly the gross credit. -/
theorem spend_accepted (h : Refines m) {s : m.S} {x y : m.FL} {p : m.Pos} {loss gross : Std.U64}
    (hs : m.funded s = some x) (hx : m.spend_funded_loss s p loss gross = ok (.Ok (some y))) :
    gross.val ≤ (m.remaining x).val ∧ gross.val ≤ (m.entry p).val ∧
    loss.val ≤ (m.allocated p).val ∧
    (m.remaining y).val = min ((m.remaining x).val - gross.val + loss.val) U64_MAX ∧
    (m.spent y).val = (m.spent x).val + gross.val := by
  have hr := (h.spend s p loss gross).ok_spec hx
  rw [hs] at hr
  cases hq : spend (some ((m.remaining x).val, (m.spent x).val)) (m.allocated p).val
      (m.entry p).val loss.val gross.val with
  | none => simp only [Option.map, Model.rdFL, hq, optE] at hr; cases hr
  | some v =>
    simp only [Option.map, Model.rdFL, hq, optE] at hr
    cases v with
    | none => cases hr
    | some w =>
      have hw : ((m.remaining y).val, (m.spent y).val) = w := by
        cases hr; rfl
      subst hw
      obtain ⟨a1, a2, a3, a4, -, a6, -⟩ := spend_ok hq
      exact ⟨a1, a2, a3, a6, a4⟩

/-- `apply_live_close_full_solvency_plan` never fails; the account it returns holds the given
    observation, the candidate's four funding fields, the plan's live liability, next revision and
    next funded loss, and every other field of the input. -/
theorem apply_close_writes (h : Refines m) (s : m.S) (o : m.O) (f : m.F) (p : m.Pl) :
    ∃ s', m.apply_live_close_full_solvency_plan s o f p = ok (.Ok s') ∧
      m.obs s' = o ∧ m.fund s' = m.fundOf f ∧ m.liab s' = m.liabOf (m.planLive p) ∧
      m.revision s' = m.planRevision p ∧ m.funded s' = m.planFunded p ∧ m.idS s' = m.idS s :=
  h.apply_close s o f p

end Headline.SolvencyClose
