/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Funding
public import Props.FundingM

/-!
# Headline theorems on the extracted funding functions

Headline theorems on the extracted funding functions, from `Interface.Funding` and the
properties in `Props/FundingM.lean`.

Rust source: `funding.rs` and `num/i128.rs` under `programs/engine/src` at commit 8f7606dd, as
`Interface.Funding` gives it.

The theorems take the `Refines` statements of `Interface.Funding` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Funding
open Interface.Funding ColadaEngineM.Funding

variable {m : Model}

/-- An `Except` whose `mapError` is `.ok a` is `.ok a` (`Interface.mapError_ok`). -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a :=
  Interface.mapError_ok h

theorem i64_in (x : Std.I64) : I64_MIN ≤ x.val ∧ x.val ≤ I64_MAX := by
  have h := x.hBounds
  have c := consts
  simp only [IScalarTy.numBits, Nat.add_one_sub_one, Int.reducePow, Int.reduceNeg] at h
  rw [c.2.2.1, c.2.2.2.1]
  omega

/-- When `funding_rate_q64_64_from_premium_q32` answers `r`, `r` lies within `±RATE_CAP`, is 0
    inside the deadband (`|premium| < 2147480`) and never has the opposite sign of the premium. -/
theorem rate_props (h : Refines m) {p : Std.I64} {r : Std.I128}
    (hx : m.funding_rate_q64_64_from_premium_q32 p = ok (.Ok r)) :
    -RATE_CAP ≤ r.val ∧ r.val ≤ RATE_CAP ∧ (p.val.natAbs < 2147480 → r.val = 0) ∧
      (0 < r.val → 0 < p.val) ∧ (r.val < 0 → p.val < 0) := by
  have hs := mapError_ok (Interface.Refines.ok_spec (h.funding_rate_q64_64_from_premium_q32 p) hx)
  rw [fundingRate_closed p.val (i64_in p)] at hs
  have hr : rateClosed p.val = r.val := Except.ok.inj hs
  rw [← hr]
  exact ⟨(rateClosed_bounds _).1, (rateClosed_bounds _).2, rateClosed_deadband _,
    (rateClosed_sign _).1, (rateClosed_sign _).2⟩

/-- From a carry strictly between -9000 and 9000, a successful `funding_index_step_q64_64` over
    `k` slots creates and loses no funding: `index · 9000 + carry` grows by exactly `rate · k`;
    the new carry stays strictly between -9000 and 9000, the rate is kept and the accrual slot
    moves by `k`. -/
theorem index_step_conserves (h : Refines m) {index carry rate : Std.I128} {last k : Std.U64}
    {s : m.St} (hc : -9000 < carry.val ∧ carry.val < 9000)
    (hx : m.funding_index_step_q64_64 index carry last k rate = ok (.Ok s)) :
    (m.cumulative_funding_index_q64_64 s).val * 9000 +
        (m.funding_index_pre_division_remainder s).val =
        index.val * 9000 + carry.val + rate.val * k.val ∧
      -9000 < (m.funding_index_pre_division_remainder s).val ∧
      (m.funding_index_pre_division_remainder s).val < 9000 ∧
      (m.funding_rate_q64_64_per_9000_slots s).val = rate.val ∧
      (m.last_funding_accrual_slot s).val = last.val + k.val := by
  have hs := mapError_ok
    (Interface.Refines.ok_spec (h.funding_index_step_q64_64 index carry last k rate) hx)
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := indexStep_invariant _ _ _ _ _ _ hc hs
  exact ⟨h1, h2, h3, h4, h5⟩

end Headline.Funding
