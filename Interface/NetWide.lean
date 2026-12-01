/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.NetWideM

/-!
# Interface of `wide`, nested in `net_exposure_within_limit`

`wide` (solvency.rs:791 at d8a4d29f of the Colada program repository), the function nested in
`accounting::solvency::net_exposure_within_limit`, stated alone: its signature as Aeneas gives it,
and what it returns, against `Spec/NetWideM.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.NetWide

/-- The extracted function. -/
structure Model where
  wide : Std.U64 → Std.U64 → Result (Std.U64 × Std.U64)

/-- On every input, `wide` returns (no panic, no failed arithmetic check) a pair of 64-bit numbers
    whose values are the high and low limbs of the product, `Spec.NetWideM.wide`. -/
structure Refines (m : Model) : Prop where
  wide : ∀ a b : Std.U64, ∃ hi lo : Std.U64,
    m.wide a b = ok (hi, lo) ∧ (hi.val, lo.val) = Spec.NetWideM.wide a.val b.val

end Interface.NetWide
