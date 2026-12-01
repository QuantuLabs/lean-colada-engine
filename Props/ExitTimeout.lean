/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ExitTimeout

/-!
# Properties of the oracle-free exit timeout rule

Properties of the oracle-free exit timeout rule (`Spec/ExitTimeout.lean`).

Rust source: `oracle/liveness.rs` and `accounting/terminal.rs` under `programs/engine/src` at commit
8f7606dd, as `Spec.ExitTimeout` gives it.

Proven on the specification only; `Headline.ExitTimeout` and `Headline.Readers` state them on the
extracted functions.
-/

@[expose] public section

namespace RealSpec.ExitTimeout

/-- A rule with larger thresholds implies the rule with smaller ones. -/
theorem rule_mono {a a' : Nat} {b b' : Int} (ha : a' ≤ a) (hb : b' ≤ b) {nowSlot slot : Nat}
    {nowUnix publishTime : Int} {validUntil : Nat}
    (h : rule a b nowSlot slot nowUnix publishTime validUntil = true) :
    rule a' b' nowSlot slot nowUnix publishTime validUntil = true := by
  unfold rule at *
  simp only [decide_eq_true_eq] at *
  omega

/-- The retained exit implies the exit timeout. -/
theorem retained_timeout {nowSlot slot : Nat} {nowUnix publishTime : Int} {validUntil : Nat}
    (h : retained nowSlot slot nowUnix publishTime validUntil = true) :
    timeout nowSlot slot nowUnix publishTime validUntil = true :=
  rule_mono (by decide) (by decide) h

/-- Both clocks must pass their threshold: the timeout is false while the slot clock has not
    passed `slot + 3600`, or while the time clock has not passed `publishTime + 1800`. -/
theorem timeout_needs_both {nowSlot slot : Nat} {nowUnix publishTime : Int} {validUntil : Nat}
    (h : timeout nowSlot slot nowUnix publishTime validUntil = true) :
    slot + 3600 < nowSlot ∧ publishTime + 1800 < nowUnix ∧ validUntil < nowSlot := by
  unfold timeout rule at h
  simp only [decide_eq_true_eq] at h
  omega

end RealSpec.ExitTimeout
