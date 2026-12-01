/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.ConvertM

/-!
# Interface of the four `convert` functions that do not use `U256`

The four functions of `convert` that do not use `U256`, at 8f7606dd (`8f7606dd` of the Colada
program repository; the same bodies, one line lower, at 006d4f53 and 3131d3ec):
`compose_dispersion_bps` (convert.rs:36), `AuthenticatedQuoteCap::from_authenticated_parent`
(convert.rs:63), `collateral_scale` (convert.rs:82) and `checked_price_bounds` (convert.rs:92).
Their signatures as Aeneas gives them, and what they return, stated against
`Spec/ConvertM.lean`, a `MathError` read as `ColadaEngineM.MathError`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Convert
open ColadaEngineM (MathError PriceBoundsQ64 collateralScale checkedPriceBounds)
open RealSpec.ConvertM (composeDispersion)

/-- The extracted functions, the error type of the extraction (`MathError`, read as
    `ColadaEngineM.MathError` through `math`) and the two fields of `PriceBoundsQ64`. -/
structure Model where
  ME : Type
  math : ME → MathError
  PB : Type
  p_lo : PB → Std.U128
  p_hi : PB → Std.U128
  compose_dispersion_bps : Std.U16 → Std.U16 → Result (core.result.Result Std.U16 ME)
  from_authenticated_parent : Std.U64 → Result Std.U64
  collateral_scale : Std.U8 → Result (core.result.Result Std.U64 ME)
  checked_price_bounds : Std.U128 → Std.U128 → Result (core.result.Result PB ME)

/-- A Rust `Result<T, MathError>` read as an `Except`, the `Ok` value through `f`. -/
def Model.read (m : Model) {T V : Type} (f : T → V) :
    core.result.Result T m.ME → Except MathError V
  | .Ok x => .ok (f x)
  | .Err e => .error (m.math e)

/-- A `PriceBoundsQ64` read through its two fields. -/
def Model.bounds (m : Model) (b : m.PB) : PriceBoundsQ64 := ⟨(m.p_lo b).val, (m.p_hi b).val⟩

/-- On every input, each function returns (no panic, no failed arithmetic check) and its Rust
    result reads as the specification of the same name; `from_authenticated_parent` returns its
    argument; `MathError` is read one to one. -/
structure Refines (m : Model) : Prop where
  compose_dispersion_bps : ∀ (l r : Std.U16), ∃ x, m.compose_dispersion_bps l r = ok x ∧
    m.read (·.val) x = composeDispersion l.val r.val
  from_authenticated_parent : ∀ v, m.from_authenticated_parent v = ok v
  collateral_scale : ∀ (d : Std.U8), ∃ x, m.collateral_scale d = ok x ∧
    m.read (·.val) x = collateralScale d.val
  checked_price_bounds : ∀ (lo hi : Std.U128), ∃ x, m.checked_price_bounds lo hi = ok x ∧
    m.read m.bounds x = checkedPriceBounds lo.val hi.val
  math_inj : ∀ a b, m.math a = m.math b → a = b

end Interface.Convert
