/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Error
public import Spec.RouteActivation

/-!
# Interface of the extracted `oracle::route::activation_depth_quote_e6`

Interface of the extracted `oracle::route::activation_depth_quote_e6`
(programs/engine/src/oracle/route.rs:355, engine tree d8a4d29f), stated against
`Spec/RouteActivation.lean`. `MathError` is read as `Interface.Error.MathErr`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RouteActivation
open Spec.RouteActivation

/-- The extracted function, with an abstract `MathError` `E` read through `math`. -/
structure Model where
  E : Type
  math : E → Interface.Error.MathErr
  activation_depth_quote_e6 : Std.U64 → Std.U128 → Std.U8 → Std.U64 →
    Result (core.result.Result Std.U64 E)

/-- On every input `activation_depth_quote_e6` returns (never panics, never fails an arithmetic
    check, never refuses with another error) `activationDepthQuoteE6` of its four numbers (seed
    atoms, low price, collateral decimals, normalized cap), and `OutOfEnvelope` when that is
    none. -/
structure Refines (m : Model) : Prop where
  activation_depth_quote_e6 : ∀ (seed : Std.U64) (price : Std.U128) (d : Std.U8) (cap : Std.U64),
    ∃ r, m.activation_depth_quote_e6 seed price d cap = ok r ∧
      (∀ v, activationDepthQuoteE6 seed.val price.val d.val cap.val = some v →
        ∃ x, r = .Ok x ∧ x.val = v) ∧
      (activationDepthQuoteE6 seed.val price.val d.val cap.val = none →
        ∃ e, r = .Err e ∧ m.math e = .OutOfEnvelope)

end Interface.RouteActivation
