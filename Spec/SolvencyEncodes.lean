/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `solvency_encodes_to`

Hand specification of `solvency_encodes_to` (accounting/solvency.rs:122, programs/engine at the
program candidate d8a4d29f); nothing here is extracted. The function encodes a solvency account
and compares the bytes written with the bytes given. The answer of the encoder is a parameter:
the bytes it writes, or the code of its error.

A hand-written model: `Interface.SolvencyEncodes` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace RealSpec.SolvencyEncodes

/-- `solvency_encodes_to`: the refusal of the encoder, else whether the bytes it writes are the
    bytes given. -/
def encodesTo {B : Type} [DecidableEq B] (enc : Except Nat B) (bytes : B) : Except Nat Bool :=
  match enc with
  | .error c => .error c
  | .ok v => .ok (decide (v = bytes))

/-- The answer is `true` exactly when the encoder writes the bytes given. -/
theorem encodesTo_true {B : Type} [DecidableEq B] {enc : Except Nat B} {bytes : B} :
    encodesTo enc bytes = .ok true ↔ enc = .ok bytes := by
  cases enc with
  | error c => simp [encodesTo]
  | ok v => simp [encodesTo]

/-- A refusal of the encoder is the answer, with the same code. -/
theorem encodesTo_error {B : Type} [DecidableEq B] {bytes : B} (c : Nat) :
    encodesTo (.error c) bytes = .error c := rfl

end RealSpec.SolvencyEncodes
