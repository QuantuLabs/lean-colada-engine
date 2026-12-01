/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.PointValueCmp

/-!
# Headline theorems on the extracted `point_value_cmp`

Headline theorems on the extracted `point_value_cmp` (solvency.rs:807 at the program's release
tree 5b65de6c), from `Interface.PointValueCmp`.

The theorems take the `Refines` statements of `Interface.PointValueCmp` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.PointValueCmp
open Interface.PointValueCmp RealSpec.NetFloorM

variable {m : Model}

/-- For every 128-bit base and 64-bit point, quote and bps, `point_value_cmp` returns (no panic,
    no failed check) the exact comparison of `base · point · 10000` and `quote · bps · 2^64`, the
    two products taken as natural numbers. The theorem states the returned value only: it does
    not state the intermediate limbs or carries of the computation.

    `Headline.NetFloor.point_value_cmp_exact` states the same comparison on the model of
    `Interface.NetFloor`, which gives the function at commit d8a4d29f (solvency.rs:822) together
    with `net_exposure_above_floor_allowed`. -/
theorem exact (h : Refines m) (base : Std.U128) (point quote bps : Std.U64) :
    m.point_value_cmp base point quote bps =
      ok (compare (base.val * point.val * 10000) (quote.val * bps.val * 2 ^ 64)) :=
  h.point_value_cmp base point quote bps

/-- `Greater` exactly when `quote · bps · 2^64 < base · point · 10000`. -/
theorem gt_iff (h : Refines m) (base : Std.U128) (point quote bps : Std.U64) :
    m.point_value_cmp base point quote bps = ok Ordering.gt ↔
      quote.val * bps.val * 2 ^ 64 < base.val * point.val * 10000 := by
  rw [exact h]
  constructor
  · intro e; exact Nat.compare_eq_gt.mp (Result.ok_injective e)
  · intro e; rw [Nat.compare_eq_gt.mpr e]

/-- `Less` exactly when `base · point · 10000 < quote · bps · 2^64`. -/
theorem lt_iff (h : Refines m) (base : Std.U128) (point quote bps : Std.U64) :
    m.point_value_cmp base point quote bps = ok Ordering.lt ↔
      base.val * point.val * 10000 < quote.val * bps.val * 2 ^ 64 := by
  rw [exact h]
  constructor
  · intro e; exact Nat.compare_eq_lt.mp (Result.ok_injective e)
  · intro e; rw [Nat.compare_eq_lt.mpr e]

end Headline.PointValueCmp
