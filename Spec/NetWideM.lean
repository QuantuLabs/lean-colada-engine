/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `wide`

Hand specification of `wide` (solvency.rs:791 at the program candidate d8a4d29f), the function
nested in `accounting::solvency::net_exposure_within_limit`: the product of two 64-bit numbers as
its high and low 64-bit limbs. No extracted code.

A hand-written model: `Interface.NetWide` states the equality of the extracted functions with it.
-/

@[expose] public section
namespace Spec.NetWideM

/-- `wide(a, b)`: `a × b` as (high limb, low limb), each of 64 bits. -/
def wide (a b : Nat) : Nat × Nat := (a * b / 2 ^ 64, a * b % 2 ^ 64)

end Spec.NetWideM
