/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.ProgramError

/-!
# Headline theorems on the four extracted conversions to `solana_program_error::ProgramError`

Headline theorems on the four extracted conversions to `solana_program_error::ProgramError`
(programs/engine at commit d8a4d29f, feature `solana`), from `Interface.ProgramError`: none
fails; what each returns; a `ColadaError`, a `MatcherError` or a `MathError` converted to
`ProgramError` directly or through `EngineError` gives the same `ProgramError`; and two distinct
`EngineError`s never give the same `ProgramError`.

Rust source: `error.rs` under `programs/engine/src` at commit d8a4d29f, as `Interface.ProgramError`
gives it.

The theorems take the `Refines` statements of `Interface.ProgramError` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.ProgramError
open Interface.ProgramError Spec.ProgramErrorM
open Interface.Error (MathErr mathCode)

variable {m : Model}

/-- An `EngineError` whose code is below `2^32` is `Custom` of that code. -/
theorem eng_custom_of_code {e : Eng} {c : Nat} (hc : e.code = c) (hlt : c < 2 ^ 32) :
    e = .custom c := by
  subst hc
  cases e with
  | custom c' => rfl
  | invalidArgument => exact absurd hlt (Nat.lt_irrefl _)
  | invalidInstructionData => exact absurd hlt (Nat.not_lt.2 (Nat.le_add_right _ _))
  | invalidAccountData => exact absurd hlt (Nat.not_lt.2 (Nat.le_add_right _ _))
  | arithmeticOverflow => exact absurd hlt (Nat.not_lt.2 (Nat.le_add_right _ _))
  | uninitializedAccount => exact absurd hlt (Nat.not_lt.2 (Nat.le_add_right _ _))

/-- `ofEngine` sends distinct `EngineError`s to distinct `ProgramError`s. -/
theorem ofEngine_inj {x y : Eng} (h : ofEngine x = ofEngine y) : x = y := by
  cases x <;> cases y <;> first | rfl | (injection h with h; rw [h]) | cases h

theorem mathCode_lt (x : MathErr) : mathCode x < 2 ^ 32 := by
  have h : mathCode x ≤ 72 := by cases x <;> decide
  exact Nat.lt_of_le_of_lt h (by decide)

/-- None of the four conversions to `ProgramError` fails. -/
theorem never_fail (h : Refines m) :
    (∀ e, ∃ p, m.prog_of_matcher e = ok p) ∧ (∀ e, ∃ p, m.prog_of_colada e = ok p) ∧
      (∀ e, ∃ p, m.prog_of_engine e = ok p) ∧ (∀ e, ∃ p, m.prog_of_math e = ok p) :=
  ⟨fun e => let ⟨p, hp, _⟩ := h.prog_of_matcher e; ⟨p, hp⟩,
   fun e => let ⟨p, hp, _⟩ := h.prog_of_colada e; ⟨p, hp⟩,
   fun e => let ⟨p, hp, _⟩ := h.prog_of_engine e; ⟨p, hp⟩,
   fun e => let ⟨p, hp, _⟩ := h.prog_of_math e; ⟨p, hp⟩⟩

/-- `From<ColadaError> for ProgramError` gives `Custom` of the variant's number, below `2^32`. -/
theorem of_colada_custom (h : Refines m) (e : m.Colada) :
    ∃ p, m.prog_of_colada e = ok p ∧ m.prog p = .custom (m.coladaNum e) ∧
      m.coladaNum e < 2 ^ 32 :=
  let ⟨p, hp, hq⟩ := h.prog_of_colada e
  ⟨p, hp, hq, h.error.colada_lt e⟩

/-- `From<MatcherError> for ProgramError` gives `Custom` of the variant's number, below
    `2^32`. -/
theorem of_matcher_custom (h : Refines m) (e : m.Matcher) :
    ∃ p, m.prog_of_matcher e = ok p ∧ m.prog p = .custom (m.matcherNum e) ∧
      m.matcherNum e < 2 ^ 32 :=
  let ⟨p, hp, hq⟩ := h.prog_of_matcher e
  ⟨p, hp, hq, h.error.matcher_lt e⟩

/-- `From<MathError> for ProgramError` gives `Custom` of the code 12, 13, 22, 29 or 72 that
    `mathCode` names. -/
theorem of_math_custom (h : Refines m) (e : m.Math) :
    ∃ p, m.prog_of_math e = ok p ∧ m.prog p = .custom (mathCode (m.math e)) :=
  h.prog_of_math e

/-- `From<EngineError> for ProgramError` keeps the name of a built-in error and the code of a
    `Custom` one. -/
theorem of_engine (h : Refines m) (e : m.E) :
    ∃ p, m.prog_of_engine e = ok p ∧ m.prog p = ofEngine (m.eng e) :=
  h.prog_of_engine e

/-- Two `EngineError`s that give the same `ProgramError` are the same. -/
theorem of_engine_inj (h : Refines m) {a b : m.E} {p : m.P} (ha : m.prog_of_engine a = ok p)
    (hb : m.prog_of_engine b = ok p) : a = b := by
  obtain ⟨pa, ha', hpa⟩ := h.prog_of_engine a
  obtain ⟨pb, hb', hpb⟩ := h.prog_of_engine b
  rw [ha] at ha'; rw [hb] at hb'
  have e1 := Result.ok_injective ha'
  have e2 := Result.ok_injective hb'
  subst e1; subst e2
  exact h.eng_inj a b (ofEngine_inj (hpa.symm.trans hpb))

/-- A `ProgramError` is `Custom c` after the conversion of an `EngineError` exactly when the
    `EngineError` was `Custom c`. -/
theorem of_engine_custom_iff (h : Refines m) {e : m.E} {p : m.P}
    (hp : m.prog_of_engine e = ok p) (c : Nat) :
    m.prog p = .custom c ↔ m.eng e = .custom c := by
  obtain ⟨p', hp', hq⟩ := h.prog_of_engine e
  rw [hp] at hp'
  have e1 := Result.ok_injective hp'
  subst e1
  rw [hq]
  constructor
  · intro hc
    exact ofEngine_inj (x := m.eng e) (y := .custom c) hc
  · intro hc
    rw [hc]; rfl

/-- A `ColadaError` converted to `ProgramError` directly, or first to `EngineError` and then to
    `ProgramError`, gives the same `ProgramError`. -/
theorem of_colada_via_engine (h : Refines m) (e : m.Colada) :
    ∃ r p, m.from_colada e = ok r ∧ m.prog_of_engine r = ok p ∧ m.prog_of_colada e = ok p := by
  obtain ⟨r, hr, hc⟩ := h.error.from_colada e
  have he : m.eng r = .custom (m.coladaNum e) := eng_custom_of_code hc (h.error.colada_lt e)
  obtain ⟨p, hp, hpq⟩ := h.prog_of_engine r
  obtain ⟨p', hp', hpq'⟩ := h.prog_of_colada e
  rw [he] at hpq
  have hpp : p = p' := h.prog_inj p p' (hpq.trans hpq'.symm)
  subst hpp
  exact ⟨r, p, hr, hp, hp'⟩

/-- A `MatcherError` converted to `ProgramError` directly, or through `EngineError`, gives the
    same `ProgramError`. -/
theorem of_matcher_via_engine (h : Refines m) (e : m.Matcher) :
    ∃ r p, m.from_matcher e = ok r ∧ m.prog_of_engine r = ok p ∧
      m.prog_of_matcher e = ok p := by
  obtain ⟨r, hr, hc⟩ := h.error.from_matcher e
  have he : m.eng r = .custom (m.matcherNum e) := eng_custom_of_code hc (h.error.matcher_lt e)
  obtain ⟨p, hp, hpq⟩ := h.prog_of_engine r
  obtain ⟨p', hp', hpq'⟩ := h.prog_of_matcher e
  rw [he] at hpq
  have hpp : p = p' := h.prog_inj p p' (hpq.trans hpq'.symm)
  subst hpp
  exact ⟨r, p, hr, hp, hp'⟩

/-- A `MathError` converted to `ProgramError` is its conversion to `EngineError`, converted to
    `ProgramError` (the Rust body states it so: `EngineError::from(error).into()`). -/
theorem of_math_via_engine (h : Refines m) (e : m.Math) :
    ∃ r p, m.from_math e = ok r ∧ m.prog_of_engine r = ok p ∧ m.prog_of_math e = ok p := by
  obtain ⟨r, hr, hc⟩ := h.error.from_math e
  have he : m.eng r = .custom (mathCode (m.math e)) :=
    eng_custom_of_code hc (mathCode_lt (m.math e))
  obtain ⟨p, hp, hpq⟩ := h.prog_of_engine r
  obtain ⟨p', hp', hpq'⟩ := h.prog_of_math e
  rw [he] at hpq
  have hpp : p = p' := h.prog_inj p p' (hpq.trans hpq'.symm)
  subst hpp
  exact ⟨r, p, hr, hp, hp'⟩

end Headline.ProgramError
