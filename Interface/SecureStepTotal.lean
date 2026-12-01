/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SecureStep
public import Spec.SecureStepTotal

/-!
# The secure reference step and the open breaker on every input

`Interface.SecureStep.Refines` states the step (`secure_reference_step_at`, `secure.rs:41` under
programs/engine/src, program commit 5b65de6c; `secure_reference_step`, `:31`) for a reference
price at most `P_MAX_Q32` (and a rate below `2^55`), and the breaker
(`secure_breaker_allows_open_sides`, `:118`; `secure_breaker_allows_open`, `:114`) for a reference
price below `2^114`. `StepAtOutcome`, `StepOutcome`, `BreakerSidesOutcome` and `BreakerOutcome`
state the four functions on every input against `RealSpec.SecureStepTotal`: the value, or the
translation's failure for the way the Rust stops (`integerOverflow` for a checked `u128`
operation outside its type, `assertionFailure` for `Ord::clamp` with its lower bound above its
upper bound). `refines_of_total` recovers `Interface.SecureStep.Refines` from the four.

No extracted body: the extracted code and the proofs that it has these outcomes are kept outside
this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SecureStepTotal
open RealSpec.SecureCandidateM (StepMode candidateStepAt candidateStep breakerAllowsOpenSides
  breakerAllowsOpen P_MAX_Q32)
open RealSpec.SecureStepTotal (StepStop stepAtTotal stepTotal breakerSidesTotal breakerTotal)
open Interface.SecureStep (Model)

/-- The translation's failure for each way the step or the breaker stops: `integerOverflow` for a
    checked `u128` multiplication or addition outside its type, `assertionFailure` for the
    assertion `min <= max` of `Ord::clamp`. -/
def stopError : StepStop → Error
  | .integerOverflow => .integerOverflow
  | .clampBounds => .assertionFailure

/-- `x` has the outcome `s`: when `s` is a value `v`, `x` returns a value that `f` reads as `v`;
    when `s` is a stop `k`, `x` fails with `stopError k`. -/
def Outcome {α V : Type} (f : α → V) (x : Result α) : Except StepStop V → Prop
  | .ok v => ∃ a, x = ok a ∧ f a = v
  | .error k => x = fail (stopError k)

/-- `secure_reference_step_at` on every input: the outcome of `stepAtTotal`, the reference read
    through its four fields. -/
def StepAtOutcome (m : Model) : Prop :=
  ∀ (rate : Std.U128) (r : m.Ref) (p slot : Std.U64) (unix : Std.I64) (mode : m.Mode),
    Outcome m.ref (m.step_at rate r p slot unix mode)
      (stepAtTotal rate.val (m.ref r) p.val slot.val unix.val (m.mode mode))

/-- `secure_reference_step` on every input: the outcome of `stepTotal`. -/
def StepOutcome (m : Model) : Prop :=
  ∀ (r : m.Ref) (p slot : Std.U64) (unix : Std.I64) (mode : m.Mode),
    Outcome m.ref (m.step r p slot unix mode)
      (stepTotal (m.ref r) p.val slot.val unix.val (m.mode mode))

/-- `secure_breaker_allows_open_sides` on every input: the outcome of `breakerSidesTotal`. -/
def BreakerSidesOutcome (m : Model) : Prop :=
  ∀ (p : Std.U64) (ref : Std.U128) (buy both : Bool),
    Outcome id (m.breaker_sides p ref buy both) (breakerSidesTotal p.val ref.val buy both)

/-- `secure_breaker_allows_open` on every input: the outcome of `breakerTotal`. -/
def BreakerOutcome (m : Model) : Prop :=
  ∀ (p : Std.U64) (ref : Std.U128) (buy : Bool),
    Outcome id (m.breaker p ref buy) (breakerTotal p.val ref.val buy)

/-- An outcome carried along an equality of specification results. -/
theorem outcome_of_eq {α V : Type} {f : α → V} {x : Result α} {s t : Except StepStop V}
    (h : s = t) (ht : Outcome f x t) : Outcome f x s := by
  subst h
  exact ht

/-- An outcome carried along an equality of extracted results. -/
theorem outcome_congr {α V : Type} {f : α → V} {x y : Result α} {s : Except StepStop V}
    (h : x = y) (hy : Outcome f y s) : Outcome f x s := by
  subst h
  exact hy

/-- An `ok` outcome from the returned value and its reading. -/
theorem outcome_ok {α V : Type} {f : α → V} {x : Result α} {a : α} {v : V}
    (h : x = ok a) (hv : f a = v) : Outcome f x (.ok v) := by
  simp only [Outcome]
  exact ⟨a, h, hv⟩

/-- A `u64` value is at most `2^64 - 1`. -/
theorem u64_le (x : Std.U64) : x.val ≤ 2 ^ 64 - 1 := by
  have hx : x.val < 2 ^ 64 := by have h := x.hBounds; simpa [UScalarTy.numBits] using h
  omega

/-- The four statements on every input give back the statements inside the premises. -/
theorem refines_of_total {m : Model} (h1 : StepAtOutcome m) (h2 : StepOutcome m)
    (h3 : BreakerSidesOutcome m) (h4 : BreakerOutcome m) : Interface.SecureStep.Refines m where
  step_at rate r p slot unix mode hrate hr := by
    have t := h1 rate r p slot unix mode
    rw [RealSpec.SecureStepTotal.stepAtTotal_of_le (rate := rate.val) (r := m.ref r)
      (p := p.val) (slot := slot.val) (unix := unix.val) (mode := m.mode mode) hrate hr] at t
    exact t
  step r p slot unix mode hr := by
    have t := h2 r p slot unix mode
    rw [RealSpec.SecureStepTotal.stepTotal_of_le (r := m.ref r) (p := p.val) (slot := slot.val)
      (unix := unix.val) (mode := m.mode mode) hr] at t
    exact t
  breaker_sides p ref buy both hr := by
    have t := h3 p ref buy both
    rw [RealSpec.SecureStepTotal.breakerSidesTotal_of_lt (buy := buy) (bothSides := both)
      (u64_le p) hr] at t
    obtain ⟨a, ha, hv⟩ := t
    rw [ha, ← hv]
    rfl
  breaker p ref buy hr := by
    have t := h4 p ref buy
    rw [RealSpec.SecureStepTotal.breakerTotal_of_lt (buy := buy) (u64_le p) hr] at t
    obtain ⟨a, ha, hv⟩ := t
    rw [ha, ← hv]
    rfl

end Interface.SecureStepTotal
