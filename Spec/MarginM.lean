/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FundingM

/-!
# Margin requirements and the funded margin pair rule (module copy)

Module copy of the hand specifications `ColadaEngine/Spec/Margin.lean` (the margin requirements
and the admission table of margin pairs, `margin.rs`) and `Spec/MarginFunded.lean` (the funded
margin pair rule), for the Lean `module` proofs: the same declarations word for word, in the
namespaces `ColadaEngineM` and `RealSpec.MarginM`.

A hand-written model: `Interface.Margin` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace ColadaEngineM

/-- `u16::MAX`. -/
def Margin.U16_MAX : Nat := 2 ^ 16 - 1
open Margin (U16_MAX)

/-- Decidable equality of results, so that `decide` can check the Rust test vectors. -/
instance Margin.decEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl)
      else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-- `MarginError` (margin.rs:4), same variants and order as the Rust enum. -/
inductive MarginError where
  | overflow
  | initialMarginOutOfRange
  deriving DecidableEq, Repr

/-- `TIER0_INITIAL_MARGIN_BPS` (margin.rs:9): baseline tier opens need 5 % of notional. -/
def TIER0_INITIAL_MARGIN_BPS : Nat := 500
/-- `TIER0_MAINTENANCE_MARGIN_BPS` (margin.rs:10): baseline tier keeps 2.5 % of notional. -/
def TIER0_MAINTENANCE_MARGIN_BPS : Nat := 250
/-- `TIER1_INITIAL_MARGIN_BPS` (margin.rs:11): lower tier opens need 2 % of notional. -/
def TIER1_INITIAL_MARGIN_BPS : Nat := 200
/-- `TIER1_MAINTENANCE_MARGIN_BPS` (margin.rs:12): lower tier keeps 1 % of notional. -/
def TIER1_MAINTENANCE_MARGIN_BPS : Nat := 100
/-- `TIER1_TEMPLATE_VERSION_MIN` (margin.rs:13): first market template allowed the lower tier. -/
def TIER1_TEMPLATE_VERSION_MIN : Nat := 1
/-- `TIER1_MAX_STALENESS_SECS` (margin.rs:14, `i64`): oracle age bound of the lower tier. -/
def TIER1_MAX_STALENESS_SECS : Int := 2
/-- `TIER1_MAX_CONFIDENCE_BPS` (margin.rs:15): oracle confidence bound of the lower tier. -/
def TIER1_MAX_CONFIDENCE_BPS : Nat := 100

/-- `margin_requirement_ceil` (margin.rs:28): the margin owed on a notional at a rate in basis
    points, rounded up to the next atom, `Overflow` when it does not fit in `u64`. The two `u128`
    checks are reproduced even though a `u64 × u16` product can never reach them. -/
def marginRequirementCeil (notional marginBps : Nat) : Except MarginError Nat :=
  let numerator := notional * marginBps
  if numerator > U128_MAX then .error .overflow else
  if numerator + 9999 > U128_MAX then .error .overflow else
  let rounded := (numerator + 9999) / 10000
  if rounded > U64_MAX then .error .overflow else
  .ok rounded

/-- `initial_margin_requirement` (margin.rs:19): the initial margin owed on a notional; the
    same computation as `margin_requirement_ceil`. -/
def initialMarginRequirement (notional initialMarginBps : Nat) : Except MarginError Nat :=
  marginRequirementCeil notional initialMarginBps

/-- `validate_requested_initial_margin` (margin.rs:37): a trader may ask for a higher initial
    margin than the market's, up to 50 %, or exactly the market's rate. -/
def validateRequestedInitialMargin (requested market : Nat) : Except MarginError Unit :=
  if requested < market || (decide (requested > 5000) && requested != market) then
    .error .initialMarginOutOfRange
  else .ok ()

/-- `margin_pair_admissible` (margin.rs:46): the margin pair is the baseline 5 % / 2.5 % pair,
    or the lower 2 % / 1 % pair with an oracle at most 2 s old and at most 1 % wide. -/
def marginPairAdmissible (initialMarginBps maintenanceMarginBps : Nat)
    (maxStalenessSecs : Int) (maxConfidenceBps : Nat) : Bool :=
  (initialMarginBps == 500 && maintenanceMarginBps == 250)
    || (initialMarginBps == 200
      && maintenanceMarginBps == 100
      && decide (maxStalenessSecs > 0)
      && decide (maxStalenessSecs ≤ 2)
      && decide (maxConfidenceBps > 0)
      && decide (maxConfidenceBps ≤ 100))

/-- `is_margin_pair_admissible` (margin.rs:63): the full admission rule for a market's margin
    pair, adding the oracle switch and the template version to `margin_pair_admissible`. -/
def isMarginPairAdmissible (initialMarginBps maintenanceMarginBps : Nat) (oracleEnabled : Bool)
    (maxStalenessSecs : Int) (maxConfidenceBps templateVersion : Nat) : Bool :=
  if initialMarginBps > 10000 || maintenanceMarginBps ≥ initialMarginBps then false
  else if initialMarginBps == TIER0_INITIAL_MARGIN_BPS
      && maintenanceMarginBps == TIER0_MAINTENANCE_MARGIN_BPS then true
  else
    decide (templateVersion ≥ TIER1_TEMPLATE_VERSION_MIN)
      && oracleEnabled
      && decide (maxStalenessSecs > 0)
      && decide (maxStalenessSecs ≤ TIER1_MAX_STALENESS_SECS)
      && decide (maxConfidenceBps > 0)
      && decide (maxConfidenceBps ≤ TIER1_MAX_CONFIDENCE_BPS)
      && initialMarginBps == TIER1_INITIAL_MARGIN_BPS
      && maintenanceMarginBps == TIER1_MAINTENANCE_MARGIN_BPS

/-! Vectors from colada-engine/tests/margin.rs and tests/kani_margin.rs
    `margin_requirement_boundaries`. -/

example : marginRequirementCeil 0 U16_MAX = .ok 0 := by decide
example : marginRequirementCeil 1 1 = .ok 1 := by decide
example : marginRequirementCeil 10000 500 = .ok 500 := by decide
example : marginRequirementCeil 10001 500 = .ok 501 := by decide
example : marginRequirementCeil U64_MAX 10000 = .ok U64_MAX := by decide
example : marginRequirementCeil U64_MAX U16_MAX = .error .overflow := by decide
example : initialMarginRequirement 10001 500 = .ok 501 := by decide

example : validateRequestedInitialMargin 0 0 = .ok () := by decide
example : validateRequestedInitialMargin 499 500 = .error .initialMarginOutOfRange := by decide
example : validateRequestedInitialMargin 5000 500 = .ok () := by decide
example : validateRequestedInitialMargin 5001 500 = .error .initialMarginOutOfRange := by decide
example : validateRequestedInitialMargin 5001 5001 = .ok () := by decide
example : validateRequestedInitialMargin U16_MAX U16_MAX = .ok () := by decide
example : validateRequestedInitialMargin U16_MAX 500 = .error .initialMarginOutOfRange := by decide

example : isMarginPairAdmissible 500 250 false 0 0 0 = true := by decide
example : isMarginPairAdmissible 700 300 false 0 0 0 = false := by decide
example : isMarginPairAdmissible 200 100 true 2 100 1 = true := by decide
example : isMarginPairAdmissible 300 150 true 2 100 1 = false := by decide
example : marginPairAdmissible 500 250 10 10000 = true := by decide
example : marginPairAdmissible 200 100 2 100 = true := by decide
example : marginPairAdmissible 200 100 3 100 = false := by decide
example : marginPairAdmissible 300 150 2 100 = false := by decide

end ColadaEngineM

namespace RealSpec.MarginM

/-- `SECURE_IM_FLOOR_BPS` (secure.rs:11). -/
def SECURE_IM_FLOOR_BPS : Nat := 5000

/-- `funded_pair_admissible` (margin.rs:33): the initial margin lies in `[floor, 10⁴]`, with floor
    `SECURE_IM_FLOOR_BPS` on a secure market and 1000 otherwise, and the maintenance margin is
    non-zero and below the initial margin. -/
def fundedPair (im mm : Nat) (secure : Bool) : Bool :=
  decide ((if secure then SECURE_IM_FLOOR_BPS else 1000) ≤ im) &&
    (decide (im ≤ 10000) && (decide (mm ≠ 0) && decide (mm < im)))

end RealSpec.MarginM
