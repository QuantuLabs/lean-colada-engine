/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Quote
public import Props.QuotePropsM

/-!
# Headline theorems on the extracted quote functions of the program candidate 006d4f53

Headline theorems on the extracted quote functions of the program candidate 006d4f53, from
`Interface.Quote` and the properties in `Props/QuotePropsM.lean`: spreads in bps · 2³², prices
rounded against the trader.

The theorems take the `Refines` statements of `Interface.Quote` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Quote
open Interface.Quote RealSpec.QuoteM

variable {m : Model}

theorem u64_le_max (x : Std.U64) : x.val ≤ U64_MAX := by
  have h := x.hBounds
  simp [UScalarTy.numBits] at h
  unfold U64_MAX
  omega

/-- When `apply_spread` answers `r` for a buyer (`size > 0`), `r` is at least the price. -/
theorem apply_spread_buyer (h : Refines m) {price spread r : Std.U64} {size : Std.I64}
    {saturate : Bool} (hs : 0 < size.val)
    (hx : m.apply_spread price spread size saturate = ok (.Ok r)) :
    price.val ≤ r.val :=
  applySpreadQ32_buyer (u64_le_max price) hs
    (Interface.Refines.ok_spec (h.apply_spread price spread size saturate) hx)

/-- When `apply_spread` answers `r` for a seller (`size ≤ 0`) and the price is at least 1, `r` is
    at least 1 and at most the price. -/
theorem apply_spread_seller (h : Refines m) {price spread r : Std.U64} {size : Std.I64}
    {saturate : Bool} (hp : 1 ≤ price.val) (hs : size.val ≤ 0)
    (hx : m.apply_spread price spread size saturate = ok (.Ok r)) :
    1 ≤ r.val ∧ r.val ≤ price.val :=
  applySpreadQ32_seller hp hs
    (Interface.Refines.ok_spec (h.apply_spread price spread size saturate) hx)

/-- In saturating mode `apply_spread` answers a value on every input. -/
theorem apply_spread_saturating (h : Refines m) (price spread : Std.U64) (size : Std.I64) :
    ∃ r, m.apply_spread price spread size true = ok (.Ok r) := by
  obtain ⟨w, hw⟩ := applySpreadQ32_sat_ok price.val spread.val size.val
  obtain ⟨v, hv, -⟩ := Interface.Refines.spec_ok (h.apply_spread price spread size true) hw
  exact ⟨v, hv⟩

/-- When `effective_total_spread_q32_bps` answers `t`, `t` lies between the base spread and the
    larger of the base and the maximum total spread (bps · 2³²). -/
theorem total_spread_bounds (h : Refines m) {base maxTotal power volMult : Std.U16}
    {depth volEma t : Std.U64} {skew : Std.I64}
    (hx : m.effective_total_spread_q32_bps base maxTotal power depth volMult volEma skew =
      ok (.Ok t)) :
    base.val * 2 ^ 32 ≤ t.val ∧ t.val ≤ max base.val maxTotal.val * 2 ^ 32 :=
  totalSpreadQ32_bounds
    (Interface.Refines.ok_spec
      (h.effective_total_spread_q32_bps base maxTotal power depth volMult volEma skew) hx)

/-- When `inventory_widening_q32_bps` answers `w`, `w` is at most the cap (bps · 2³²). -/
theorem widening_le_cap (h : Refines m) {skew : Std.I64} {power cap : Std.U16}
    {depth w : Std.U64} (hx : m.inventory_widening_q32_bps skew power depth cap = ok (.Ok w)) :
    w.val ≤ cap.val * 2 ^ 32 :=
  wideningQ32_le_cap (Interface.Refines.ok_spec
      (h.inventory_widening_q32_bps skew power depth cap) hx)

/-- When `apply_signed_q32_premium` answers `mark` for a buyer (`size > 0`), `mark` is at least
    the exact `price · (1 + premium / 2³²)`, unless it is capped at `u64::MAX`. -/
theorem premium_buy (h : Refines m) {price mark : Std.U64} {prem size : Std.I64}
    {saturate : Bool} (hs : 0 < size.val)
    (hx : m.apply_signed_q32_premium price prem size saturate = ok (.Ok mark)) :
    (price.val : Int) * 2 ^ 32 + price.val * prem.val ≤ (mark.val : Int) * 2 ^ 32 ∨
      mark.val = U64_MAX :=
  applyPremiumQ32_buy hs
    (Interface.Refines.ok_spec (h.apply_signed_q32_premium price prem size saturate) hx)

/-- When `apply_signed_q32_premium` answers `mark` for a seller (`size ≤ 0`), `mark` is at most
    the exact `price · (1 + premium / 2³²)`, unless it is floored at 1. -/
theorem premium_sell (h : Refines m) {price mark : Std.U64} {prem size : Std.I64}
    {saturate : Bool} (hs : ¬ 0 < size.val)
    (hx : m.apply_signed_q32_premium price prem size saturate = ok (.Ok mark)) :
    (mark.val : Int) * 2 ^ 32 ≤ (price.val : Int) * 2 ^ 32 + price.val * prem.val ∨
      mark.val = 1 :=
  applyPremiumQ32_sell hs
    (Interface.Refines.ok_spec (h.apply_signed_q32_premium price prem size saturate) hx)

/-- A price moved by `apply_signed_q32_premium` is at least 1. -/
theorem premium_range (h : Refines m) {price mark : Std.U64} {prem size : Std.I64}
    {saturate : Bool}
    (hx : m.apply_signed_q32_premium price prem size saturate = ok (.Ok mark)) :
    1 ≤ mark.val :=
  (applyPremiumQ32_range
    (Interface.Refines.ok_spec (h.apply_signed_q32_premium price prem size saturate) hx)).1

end Headline.Quote
