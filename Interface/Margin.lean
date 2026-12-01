/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.MarginM

/-!
# Interface of the margin functions of `margin.rs`

The margin functions of `margin.rs` at commit 8f7606dd (`8f7606dd` of the Colada program
repository; the extraction of `margin` is the same at 006d4f53, and `margin.rs` is the same at
3131d3ec): `margin_requirement_ceil` (margin.rs:12), `initial_margin_requirement`
(margin.rs:4), `validate_requested_initial_margin` (margin.rs:25), `funded_pair_admissible`
(margin.rs:33) and `margin_pair_admissible` (margin.rs:45). Their signatures as Aeneas gives
them, and what they return, stated against `Spec/MarginM.lean`, the errors of the
specification read as the codes of `EngineError`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Margin
open ColadaEngineM (MarginError marginRequirementCeil initialMarginRequirement
  validateRequestedInitialMargin marginPairAdmissible)

/-- The `EngineError` code of a margin error: `Custom(12)` (`ColadaError::Overflow`) and
    `Custom(115)` (`ColadaError::InitialMarginOutOfRange`). -/
def marginCode : MarginError → Nat
  | .overflow => 12
  | .initialMarginOutOfRange => 115

/-- The extracted functions, with the error type of the extraction read through `code`. -/
structure Model where
  E : Type
  code : E → Nat
  margin_requirement_ceil : Std.U64 → Std.U16 → Result (core.result.Result Std.U64 E)
  initial_margin_requirement : Std.U64 → Std.U16 → Result (core.result.Result Std.U64 E)
  validate_requested_initial_margin : Std.U16 → Std.U16 → Result (core.result.Result Unit E)
  funded_pair_admissible : Std.U16 → Std.U16 → Bool → Result Bool
  margin_pair_admissible : Std.U16 → Std.U16 → Std.I64 → Std.U16 → Result Bool

/-- On every input, each function returns (no panic, no failed arithmetic check) and its answer
    reads as the specification of the same name. -/
structure Refines (m : Model) : Prop where
  margin_requirement_ceil : ∀ (notional : Std.U64) (bps : Std.U16),
    Interface.Refines m.code (m.margin_requirement_ceil notional bps) (·.val)
      ((marginRequirementCeil notional.val bps.val).mapError marginCode)
  initial_margin_requirement : ∀ (notional : Std.U64) (bps : Std.U16),
    Interface.Refines m.code (m.initial_margin_requirement notional bps) (·.val)
      ((initialMarginRequirement notional.val bps.val).mapError marginCode)
  validate_requested_initial_margin : ∀ (requested market : Std.U16),
    Interface.Refines m.code (m.validate_requested_initial_margin requested market) (fun _ => ())
      ((validateRequestedInitialMargin requested.val market.val).mapError marginCode)
  funded_pair_admissible : ∀ (im mm : Std.U16) (secure : Bool),
    m.funded_pair_admissible im mm secure = ok (RealSpec.MarginM.fundedPair im.val mm.val secure)
  margin_pair_admissible : ∀ (im mm : Std.U16) (staleness : Std.I64) (confidence : Std.U16),
    m.margin_pair_admissible im mm staleness confidence =
      ok (marginPairAdmissible im.val mm.val staleness.val confidence.val)

end Interface.Margin
