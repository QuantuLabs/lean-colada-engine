/-
  `wide` (solvency.rs:791 at d8a4d29f of the Colada program repository), the function nested in
  `accounting::solvency::net_exposure_within_limit`, stated alone: its signature as Aeneas gives it,
  and what it returns, against `Spec/NetWideM.lean`.
-/
module
public import Interface.Basic
public import Spec.NetWideM
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.NetWide

/-- The extracted function. -/
structure Model where
  wide : Std.U64 → Std.U64 → Result (Std.U64 × Std.U64)

/-- On every input, `wide` returns (no panic, no failed arithmetic check) a pair of 64-bit numbers
    whose values are the high and low limbs of the product, `RealSpec.NetWideM.wide`. -/
structure Refines (m : Model) : Prop where
  wide : ∀ a b : Std.U64, ∃ hi lo : Std.U64,
    m.wide a b = ok (hi, lo) ∧ (hi.val, lo.val) = RealSpec.NetWideM.wide a.val b.val

end Interface.NetWide
