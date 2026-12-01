/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.NetFloorM

/-!
# Interface of `accounting::solvency::point_value_cmp`

`accounting::solvency::point_value_cmp` (solvency.rs:807 at the program's release tree 5b65de6c,
engine tree 35112c97; wrapping 64-bit limb products from 32-bit halves and a compare of two
4-tuples of limbs): its signature as Aeneas gives it, and what it returns, stated against
`RealSpec.NetFloorM.pointValueCmp` (`Spec/NetFloorM.lean`, unchanged).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.PointValueCmp
open RealSpec.NetFloorM (pointValueCmp)

/-- The function, on a 128-bit base and 64-bit point, quote and bps. -/
structure Model where
  point_value_cmp : Std.U128 → Std.U64 → Std.U64 → Std.U64 → Result Ordering

/-- On every input, `point_value_cmp` returns (no panic, no failed arithmetic check) and answers
    the exact comparison `compare (base · point · 10000) (quote · bps · 2^64)`. -/
structure Refines (m : Model) : Prop where
  point_value_cmp : ∀ (base : Std.U128) (point quote bps : Std.U64),
    m.point_value_cmp base point quote bps =
      ok (pointValueCmp base.val point.val quote.val bps.val)

end Interface.PointValueCmp
