/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Aeneas.Std.Scalar
public import Aeneas.Std.Core.Result

/-!
# How an extracted function's answer is read at the level of a specification

Each `Interface/<Module>.lean` lists extracted functions with the signatures Aeneas gives them and
states, with `Refines`, what each one returns. The extraction proofs, kept outside this
repository, instantiate those structures with the extracted model and prove the statements;
nothing here is extracted.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface

/-- A Rust `Result<T, E>` read as `Except Nat V`: `Ok v` as `f v`, `Err e` as the error code
    `code e`. -/
def readR {T E V : Type} (code : E → Nat) (f : T → V) : core.result.Result T E → Except Nat V
  | .Ok v => .ok (f v)
  | .Err e => .error (code e)

/-- `x` returns (it never panics, never fails an arithmetic check, always terminates) and its
    Rust `Result` reads as `s`. -/
def Refines {T E V : Type} (code : E → Nat) (x : Result (core.result.Result T E)) (f : T → V)
    (s : Except Nat V) : Prop :=
  ∃ r, x = ok r ∧ readR code f r = s

namespace Refines
variable {T E V : Type} {code : E → Nat} {x : Result (core.result.Result T E)} {f : T → V}
  {s : Except Nat V}

theorem ok_spec (h : Refines code x f s) {v : T} (hx : x = ok (.Ok v)) : s = .ok (f v) := by
  obtain ⟨r, hr, hrs⟩ := h
  rw [hx] at hr
  have := Result.ok_injective hr
  subst this
  exact hrs.symm

theorem err_spec (h : Refines code x f s) {e : E} (hx : x = ok (.Err e)) :
    s = .error (code e) := by
  obtain ⟨r, hr, hrs⟩ := h
  rw [hx] at hr
  have := Result.ok_injective hr
  subst this
  exact hrs.symm

theorem spec_ok (h : Refines code x f s) {w : V} (hs : s = .ok w) :
    ∃ v, x = ok (.Ok v) ∧ f v = w := by
  obtain ⟨r, hr, hrs⟩ := h
  subst hs
  cases r with
  | Ok v => exact ⟨v, hr, Except.ok.inj hrs⟩
  | Err e => cases hrs

theorem spec_err (h : Refines code x f s) {c : Nat} (hs : s = .error c) :
    ∃ e, x = ok (.Err e) ∧ code e = c := by
  obtain ⟨r, hr, hrs⟩ := h
  subst hs
  cases r with
  | Ok v => cases hrs
  | Err e => exact ⟨e, hr, Except.error.inj hrs⟩

end Refines

/-- An `Except` whose `mapError` is `.ok w` is `.ok w`: `mapError` changes the error only. The
    `mapError_ok` of the `Headline` modules are this theorem under the name their proofs use. -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {w : α}
    (h : x.mapError f = .ok w) : x = .ok w := by
  cases x with
  | error e => cases h
  | ok v => cases h; rfl

end Interface
