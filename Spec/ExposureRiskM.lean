/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ExposureM

/-!
# Specification of `feed_oi_risk_total` and `beta_limit_quote_e6` (module copy)

Module copy of the hand specification `Spec/ExposureRisk.lean`
(`feed_oi_risk_total` and `beta_limit_quote_e6`, `exposure.rs`),
for the Lean `module` proofs: the same declarations word for word, in the namespace
`RealSpec.ExposureRiskM`.

A hand-written model: `Interface.Exposure` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.ExposureRiskM

/-- `feed_oi_risk_total` (exposure.rs:179): the funded filled notional when `funded`; otherwise
    the total open interest minus it, refused when that difference is negative. -/
def riskTotal (filled total : Nat) (funded : Bool) : Except Unit Nat :=
  if funded then .ok filled
  else if filled ≤ total then .ok (total - filled)
  else .error ()

/-- An accepted unfunded risk total and the funded filled notional add up to the total open
    interest. -/
theorem riskTotal_unfunded (filled total r : Nat) (h : riskTotal filled total false = .ok r) :
    r + filled = total := by
  unfold riskTotal at h
  by_cases h1 : filled ≤ total
  · simp only [Bool.false_eq_true, ↓reduceIte, h1, Except.ok.injEq] at h
    omega
  · simp [h1] at h

/-- `BETA_LIMIT_OFF` (exposure.rs:4): the raw limit that switches the beta limit off. -/
def BETA_LIMIT_OFF : Nat := 16777215

/-- `beta_limit_quote_e6` (exposure.rs:23): the effective limit in whole quote units (the start
    value when the raw value is zero); `none` when it is `BETA_LIMIT_OFF`; otherwise the limit
    times 10⁶. -/
def betaLimit (raw start : Nat) : Option Nat :=
  let u := RealSpec.ExposureM.effectiveBetaLimit raw start
  if u = BETA_LIMIT_OFF then none else some (u * 1000000)

end RealSpec.ExposureRiskM
