/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleFrontier
public import Interface.Stop
public import Spec.OracleFrontierTotal

/-!
# The frontier readers and checks on every input

`Interface.OracleFrontier.Refines` states `u16a`, `u32a`, `u64a`, `validate_f1` and `validate_o1`
(`oracle/frontier.rs` :19, :21, :23, :84, :122 under programs/engine/src, program commit
5b65de6c) on data that holds the bytes they read. `Stops` states their outcome on the other
inputs, and each `…_total` theorem joins the two into one statement for every input, against the
total specification of `Spec/OracleFrontierTotal.lean`.

No extracted body: the extracted code and the proofs that it satisfies `Refines` and `Stops` are
kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleFrontierTotal
open Interface.OracleFrontier

/-- The outcome of the frontier readers and checks on data shorter than their premises: `u16a`
    and `u32a` fail with `arrayOutOfBounds`; `u64a` fails with `integerOverflow` when `a + 8` is
    above `usize::MAX`, else with `panic` (its range index); `validate_f1` and `validate_o1` have
    the outcome of their total specification. -/
structure Stops (m : Model) : Prop where
  u16a : ∀ (s : Slice Std.U8) (a : Std.Usize), s.val.length < a.val + 2 →
    m.u16a s a = fail .arrayOutOfBounds
  u32a : ∀ (s : Slice Std.U8) (a : Std.Usize), s.val.length < a.val + 4 →
    m.u32a s a = fail .arrayOutOfBounds
  u64a_overflow : ∀ (s : Slice Std.U8) (a : Std.Usize), Usize.max < a.val + 8 →
    m.u64a s a = fail .integerOverflow
  u64a_range : ∀ (s : Slice Std.U8) (a : Std.Usize), a.val + 8 ≤ Usize.max →
    s.val.length < a.val + 8 → m.u64a s a = fail .panic
  validate_f1 : ∀ s : Slice Std.U8, s.val.length < 253 →
    Outcome id (m.validate_f1 s)
      ((RealSpec.OracleFrontier.validateF1Total (vals s.val)).map toR)
  validate_o1 : ∀ s : Slice Std.U8, s.val.length < 430 →
    Outcome id (m.validate_o1 s)
      ((RealSpec.OracleFrontier.validateO1Total (vals s.val)).map toR)

theorem vals_length (l : List Std.U8) : (vals l).length = l.length := by
  simp [vals]

/-- `u16a` on every input. -/
theorem u16a_total {m : Model} (h : Interface.OracleFrontier.Refines m) (t : Stops m)
    (s : Slice Std.U8) (a : Std.Usize) :
    Outcome (·.val) (m.u16a s a) (RealSpec.OracleFrontier.u16Total (vals s.val) a.val) := by
  by_cases ha : a.val + 2 ≤ s.val.length
  · rw [RealSpec.OracleFrontier.u16Total_of_le (by rw [vals_length]; exact ha)]
    exact h.u16a s a ha
  · rw [show RealSpec.OracleFrontier.u16Total (vals s.val) a.val = .error .arrayOutOfBounds by
      simp only [RealSpec.OracleFrontier.u16Total, vals_length, ha, ↓reduceIte]]
    exact t.u16a s a (by omega)

/-- `u32a` on every input. -/
theorem u32a_total {m : Model} (h : Interface.OracleFrontier.Refines m) (t : Stops m)
    (s : Slice Std.U8) (a : Std.Usize) :
    Outcome (·.val) (m.u32a s a) (RealSpec.OracleFrontier.u32Total (vals s.val) a.val) := by
  by_cases ha : a.val + 4 ≤ s.val.length
  · rw [RealSpec.OracleFrontier.u32Total_of_le (by rw [vals_length]; exact ha)]
    exact h.u32a s a ha
  · rw [show RealSpec.OracleFrontier.u32Total (vals s.val) a.val = .error .arrayOutOfBounds by
      simp only [RealSpec.OracleFrontier.u32Total, vals_length, ha, ↓reduceIte]]
    exact t.u32a s a (by omega)

/-- `u64a` on every input. -/
theorem u64a_total {m : Model} (h : Interface.OracleFrontier.Refines m) (t : Stops m)
    (s : Slice Std.U8) (a : Std.Usize) :
    Outcome (·.val) (m.u64a s a)
      (RealSpec.OracleFrontier.u64Total Usize.max (vals s.val) a.val) := by
  by_cases ho : Usize.max < a.val + 8
  · rw [show RealSpec.OracleFrontier.u64Total Usize.max (vals s.val) a.val =
        .error .integerOverflow by simp only [RealSpec.OracleFrontier.u64Total, ho, ↓reduceIte]]
    exact t.u64a_overflow s a ho
  · by_cases ha : a.val + 8 ≤ s.val.length
    · rw [RealSpec.OracleFrontier.u64Total_of_le (by rw [vals_length]; exact ha)
        (by rw [vals_length]; exact Slice.length_ineq s)]
      exact h.u64a s a ha
    · rw [show RealSpec.OracleFrontier.u64Total Usize.max (vals s.val) a.val = .error .panic by
        simp only [RealSpec.OracleFrontier.u64Total, vals_length, ho, ha, ↓reduceIte]]
      exact t.u64a_range s a (by omega) (by omega)

/-- `validate_f1` on every input. -/
theorem validate_f1_total {m : Model} (h : Interface.OracleFrontier.Refines m) (t : Stops m)
    (s : Slice Std.U8) :
    Outcome id (m.validate_f1 s)
      ((RealSpec.OracleFrontier.validateF1Total (vals s.val)).map toR) := by
  by_cases hs : 253 ≤ s.val.length
  · rw [RealSpec.OracleFrontier.validateF1Total_of_le (by rw [vals_length]; exact hs)]
    exact ⟨_, h.validate_f1 s hs, rfl⟩
  · exact t.validate_f1 s (by omega)

/-- `validate_o1` on every input. -/
theorem validate_o1_total {m : Model} (h : Interface.OracleFrontier.Refines m) (t : Stops m)
    (s : Slice Std.U8) :
    Outcome id (m.validate_o1 s)
      ((RealSpec.OracleFrontier.validateO1Total (vals s.val)).map toR) := by
  by_cases hs : 430 ≤ s.val.length
  · rw [RealSpec.OracleFrontier.validateO1Total_of_le (by rw [vals_length]; exact hs)]
    exact ⟨_, h.validate_o1 s hs, rfl⟩
  · exact t.validate_o1 s (by omega)

end Interface.OracleFrontierTotal
