/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `terminal_proof::validate_lifecycle`

Hand specification of `terminal_proof::validate_lifecycle`
(programs/shared/src/terminal_proof.rs:130), colada-shared at the program candidate edba36ea, as a
Lean `module`. Byte lists, nothing extracted.

A hand-written model: `Shared.Interface.TerminalProof` states the equality of the extracted
functions with it.
-/

@[expose] public section
namespace Shared.Spec.TerminalProof

/-- `ErrorAbi` (terminal_proof.rs:15): the program whose error codes are returned. -/
inductive Abi where
  | wrapper
  | matcher
deriving DecidableEq

/-- `ErrorAbi::incomplete_lifecycle` (terminal_proof.rs:30): `Custom(75)` for the wrapper,
    `Custom(60)` for the matcher. -/
def incompleteLifecycle : Abi → Nat
  | .wrapper => 75
  | .matcher => 60

/-- The test of `validate_lifecycle`: the market's byte 9 is 4; the runtime's byte 9 is 2, its
    bytes 360 and 361 are 6 and 3, its byte 362 is 0 or 2 and its byte 363 is 3; the view's byte 9
    is 4 and its byte 226 is 3; the obligations are zero. -/
def lifecycleDone (market runtime view : List Nat) (obligationsZero : Bool) : Bool :=
  decide (market[9]? = some 4) && decide (runtime[9]? = some 2) &&
    decide (runtime[360]? = some 6) && decide (runtime[361]? = some 3) &&
    (decide (runtime[362]? = some 0) || decide (runtime[362]? = some 2)) &&
    decide (runtime[363]? = some 3) && decide (view[9]? = some 4) &&
    decide (view[226]? = some 3) && obligationsZero

/-- `validate_lifecycle` (terminal_proof.rs:130): `Ok` when the test passes, otherwise the
    incomplete-lifecycle error of the ABI. -/
def validateLifecycle (market runtime view : List Nat) (obligationsZero : Bool) (abi : Abi) :
    Except Nat Unit :=
  if lifecycleDone market runtime view obligationsZero then .ok ()
  else .error (incompleteLifecycle abi)

end Shared.Spec.TerminalProof
