/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SolvencyEncodes

/-!
# Headline theorems on the extracted `solvency_encodes_to`

Headline theorems on the extracted `solvency_encodes_to`, from `Interface.SolvencyEncodes` and
the specification of `Spec/SolvencyEncodes.lean`.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.SolvencyEncodes` gives it.

The theorems take the `Refines` statements of `Interface.SolvencyEncodes` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SolvencyEncodes
open Interface.SolvencyEncodes RealSpec.SolvencyEncodes

variable {m : Model}

/-- When the encoder writes bytes on the account, the function answers whether they are the bytes
    given. -/
theorem encodes_to_eq (hm : Refines m) {s : m.S} {b v : m.B} (he : m.encode s = ok (.Ok v)) :
    m.solvency_encodes_to s b = ok (.Ok (decide (v = b))) := by
  obtain ⟨r, hr, hs⟩ := hm.encodes_to s b _ he
  rw [hr]
  cases r with
  | Ok x =>
    have hx : Except.ok (ε := Nat) x = Except.ok (decide (v = b)) := hs
    cases hx
    rfl
  | Err e =>
    have hx : Except.error (α := Bool) (m.code e) = Except.ok (decide (v = b)) := hs
    cases hx

/-- In particular the function answers `true` exactly when the encoder writes the bytes given. -/
theorem encodes_to_true (hm : Refines m) {s : m.S} {b v : m.B} (he : m.encode s = ok (.Ok v)) :
    m.solvency_encodes_to s b = ok (.Ok true) ↔ v = b := by
  rw [encodes_to_eq hm he]
  constructor
  · intro h
    have h' := Result.ok_injective h
    simp only [core.result.Result.Ok.injEq, decide_eq_true_eq] at h'
    exact h'
  · intro h
    simp [h]

/-- When the encoder refuses the account, the function refuses it with an error of the same
    code. -/
theorem encodes_to_refused (hm : Refines m) {s : m.S} {b : m.B} {e : m.E}
    (he : m.encode s = ok (.Err e)) :
    ∃ e', m.solvency_encodes_to s b = ok (.Err e') ∧ m.code e' = m.code e := by
  obtain ⟨r, hr, hs⟩ := hm.encodes_to s b _ he
  cases r with
  | Ok x =>
    have hx : Except.ok (ε := Nat) x = Except.error (m.code e) := hs
    cases hx
  | Err e' =>
    have hx : Except.error (α := Bool) (m.code e') = Except.error (m.code e) := hs
    injection hx with hc
    exact ⟨e', hr, hc⟩

end Headline.SolvencyEncodes
