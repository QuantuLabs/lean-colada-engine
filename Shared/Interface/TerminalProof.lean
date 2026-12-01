/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Shared.Interface.Basic
public import Shared.Spec.TerminalProof
public import Aeneas.Std.Slice

/-!
# Interface of the extracted `terminal_proof::validate_lifecycle`

Interface of the extracted `terminal_proof::validate_lifecycle` (terminal_proof.rs:130),
colada-shared at the program candidate edba36ea.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Shared.Interface.TerminalProof
open Shared.Spec.TerminalProof Shared.Interface

/-- The extracted function, with the error type of the extraction (`ProgramError`) and its reading
    as a code, and the extraction's `ErrorAbi` and its reading. -/
structure Model where
  E : Type
  code : E → Nat
  Abi : Type
  abi : Abi → Shared.Spec.TerminalProof.Abi
  validate_lifecycle : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Bool → Abi →
    Result (core.result.Result Unit E)

/-- `validate_lifecycle` (terminal_proof.rs:130). With at least 10 market bytes, 364 runtime bytes
    and 227 view bytes, it returns (never panics) `validateLifecycle`. On any data, an `Ok` answer
    means that the test passed. -/
structure Refines (m : Model) : Prop where
  validate_lifecycle : ∀ market runtime view oz a, 10 ≤ market.val.length →
    364 ≤ runtime.val.length → 227 ≤ view.val.length →
    _root_.Interface.Refines m.code (m.validate_lifecycle market runtime view oz a) (fun _ => ())
      (validateLifecycle (vals market.val) (vals runtime.val) (vals view.val) oz (m.abi a))
  lifecycle_ok : ∀ market runtime view oz a,
    m.validate_lifecycle market runtime view oz a = ok (.Ok ()) →
      lifecycleDone (vals market.val) (vals runtime.val) (vals view.val) oz = true

end Shared.Interface.TerminalProof
