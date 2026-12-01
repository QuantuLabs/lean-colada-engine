/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

/-!
# Specification of the funded margin pair rule

Hand-written specification of the funded margin pair rule, `programs/engine/src/margin.rs`
(commit 8f7606dd). The other margin functions keep the specification of the public engine,
`ColadaEngine.Spec.Margin`, whose Rust bodies are the same.
-/

namespace RealSpec.Margin

/-- `SECURE_IM_FLOOR_BPS` (secure.rs:11). -/
def SECURE_IM_FLOOR_BPS : Nat := 5000

/-- `funded_pair_admissible` (margin.rs:33): the initial margin lies in `[floor, 10⁴]`, with floor
    `SECURE_IM_FLOOR_BPS` on a secure market and 1000 otherwise, and the maintenance margin is
    non-zero and below the initial margin. -/
def fundedPair (im mm : Nat) (secure : Bool) : Bool :=
  decide ((if secure then SECURE_IM_FLOOR_BPS else 1000) ≤ im) &&
    (decide (im ≤ 10000) && (decide (mm ≠ 0) && decide (mm < im)))

end RealSpec.Margin
