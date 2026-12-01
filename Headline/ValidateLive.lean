/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.ValidateLive

/-!
# Headline theorem on the extracted `validate_live_inactive_unlatched_solvency`

Headline theorem on the extracted `validate_live_inactive_unlatched_solvency`, from
`Interface.ValidateLive` and the specification of `Spec/ValidateLive.lean`.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.ValidateLive` gives it.

The theorems take the `Refines` statements of `Interface.ValidateLive` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.ValidateLive
open Interface.ValidateLive RealSpec.SolvencyCheck RealSpec.ValidateLive

variable {m : Model}

/-- A solvency account that the check accepts is live and inactive, its funding is not frozen,
    none of its four keys is zero, its last joint observation has the identity shape, and the
    bytes returned are those the encoder writes. -/
theorem validated_is_live (hm : Refines m) {s : m.S} {y : core.result.Result m.B m.E}
    (he : m.encode s = ok y) {v : m.B}
    (h : m.validate_live_inactive_unlatched_solvency s = ok (.Ok v)) :
    y = .Ok v ∧ (m.rdS s).ready ∧ (m.obs s).identity := by
  have hs := (hm.validate s y he).ok_spec h
  obtain ⟨h1, h2, h3⟩ := validateLive_ok hs
  refine ⟨?_, h2, h3⟩
  cases y with
  | Ok w =>
    have h1' : (Except.ok w : Except Nat m.B) = Except.ok v := h1
    injection h1' with hw
    rw [hw]
  | Err e =>
    have h1' : (Except.error (m.code e) : Except Nat m.B) = Except.ok v := h1
    cases h1'

end Headline.ValidateLive
