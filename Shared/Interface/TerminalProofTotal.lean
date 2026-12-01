/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Interface.TerminalProof
public import Shared.Spec.TerminalProofTotal
public import Interface.Stop

/-!
# `validate_lifecycle` on every input, against the extracted function

`Shared.Interface.TerminalProof.Refines.validate_lifecycle` states `validate_lifecycle`
(`programs/shared/src/terminal_proof.rs:130`, program commit 5b65de6c) when the market, runtime
and view slices have at least 10, 364 and 227 bytes. `LifecycleOutcome` states it on every input
against `Shared.Spec.TerminalProofTotal.validateLifecycleTotal`: the translation's failure for
the first read past the end of a slice, otherwise the Rust `Result` read with the error's code.
`validate_lifecycle_of_total` recovers the statement inside the premise.

No extracted body: the extracted code and the proof of `LifecycleOutcome` are kept outside this
repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Shared.Interface.TerminalProofTotal
open Shared.Spec.TerminalProof (validateLifecycle)
open Shared.Spec.TerminalProofTotal (validateLifecycleTotal validateLifecycleTotal_of_le)
open Shared.Interface (vals vals_length)
open Shared.Interface.TerminalProof (Model)

/-- `validate_lifecycle` on every input: the outcome of `validateLifecycleTotal`, the Rust
    `Result` read with the error's code. -/
def LifecycleOutcome (m : Model) : Prop :=
  ∀ (market runtime view : Slice Std.U8) (oz : Bool) (a : m.Abi),
    Interface.Outcome (Interface.readR m.code (fun _ => ()))
      (m.validate_lifecycle market runtime view oz a)
      (validateLifecycleTotal (vals market.val) (vals runtime.val) (vals view.val) oz (m.abi a))

/-- The statement inside the premise, `Refines.validate_lifecycle`, from the statement on every
    input. -/
theorem validate_lifecycle_of_total {m : Model} (h : LifecycleOutcome m)
    (market runtime view : Slice Std.U8) (oz : Bool) (a : m.Abi) (hm : 10 ≤ market.val.length)
    (hr : 364 ≤ runtime.val.length) (hv : 227 ≤ view.val.length) :
    Interface.Refines m.code (m.validate_lifecycle market runtime view oz a) (fun _ => ())
      (validateLifecycle (vals market.val) (vals runtime.val) (vals view.val) oz (m.abi a)) := by
  have t := h market runtime view oz a
  rw [validateLifecycleTotal_of_le oz (m.abi a) (by rw [vals_length]; exact hm)
    (by rw [vals_length]; exact hr) (by rw [vals_length]; exact hv)] at t
  exact t

end Shared.Interface.TerminalProofTotal
