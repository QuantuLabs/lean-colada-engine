/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import ColadaEngine.Spec.Basic

/-!
# Hand specification of `compose_dispersion_bps`

Hand specification of `compose_dispersion_bps` (programs/engine/src/convert.rs:36-51, commit
8f7606dd), which has no counterpart in the old specification. Integers only, nothing extracted.
-/

namespace RealSpec.ConvertBasic

/-- `compose_dispersion_bps`: two dispersions `l` and `r` in bps composed as
    `l + r + ⌈l · r / 10000⌉`, refused with `OutOfEnvelope` above 10000 bps. -/
def composeDispersion (l r : Nat) : Except ColadaEngine.MathError Nat :=
  if 10000 < l + r + (l * r + 9999) / 10000 then .error .outOfEnvelope
  else .ok (l + r + (l * r + 9999) / 10000)

/-- The composition does not depend on the order of its arguments. -/
theorem composeDispersion_comm (l r : Nat) : composeDispersion l r = composeDispersion r l := by
  unfold composeDispersion
  rw [Nat.add_comm l r, Nat.mul_comm l r]

/-- An accepted composition is at least the sum of the two dispersions and at most 10000 bps. -/
theorem composeDispersion_ok {l r v : Nat} (h : composeDispersion l r = .ok v) :
    l + r ≤ v ∧ v ≤ 10000 := by
  unfold composeDispersion at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    subst h
    omega

/-- Composing with a zero dispersion returns the other one. -/
theorem composeDispersion_zero (r : Nat) (h : r ≤ 10000) : composeDispersion 0 r = .ok r := by
  unfold composeDispersion
  have e : 0 + r + (0 * r + 9999) / 10000 = r := by omega
  rw [e, if_neg (by omega)]

end RealSpec.ConvertBasic
