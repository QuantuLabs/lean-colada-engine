/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.TerminalFinalize

/-!
# Interface of `terminal_finalize_economic_position` with its position encoder

`terminal_finalize_economic_position` (`accounting/terminal.rs:637`, programs/engine at d8a4d29f)
with the position encoder `PositionVNext::encode` (`state/accounts.rs:849`) it calls translated
with it. The encoder checks the position's locked fee with `validate_locked_fee_bps` (0, or 100
to 5,000 bps), then the position with `validate_intrinsic`, read through its answer
(`intrinsic`); it accepts a position exactly when both pass, and refuses the others with
`InvalidAccountData` (`2^32 + 2`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.TerminalFinalizeEnc
open RealSpec.TerminalFinalize

/-- The test of `validate_locked_fee_bps` (accounts.rs:1145): a fee of 0, or between 100 and 5,000
    bps. -/
def feeOk (v : Nat) : Bool := decide (v = 0) || (decide (100 ≤ v) && decide (v ≤ 5000))

/-- The models of `Interface.TerminalFinalize`, with the position's locked fee in bps (`fee`) and
    the answer of `validate_intrinsic` on the position (`intrinsic`). -/
structure Model extends Interface.TerminalFinalize.Model where
  fee : P → Nat
  intrinsic : P → Bool

/-- A position the encoder accepts: its fee passes `feeOk` and `validate_intrinsic` accepts it. -/
def Model.valid (m : Model) (p : m.P) : Bool := feeOk (m.fee p) && m.intrinsic p

/-- What the function returns on every position: `Model.spec` of `Interface.TerminalFinalize` on a
    position the encoder accepts, `InvalidAccountData` on the others. -/
def Model.answer (m : Model) (p : m.P) : Except Nat m.P :=
  if m.valid p then m.toModel.spec p else .error INVALID_DATA

/-- The statements: those of `Interface.TerminalFinalize`; the encoder returns on every position,
    with bytes on a position it accepts and with `InvalidAccountData` on the others. -/
structure Refines (m : Model) : Prop where
  base : Interface.TerminalFinalize.Refines m.toModel
  encode_ok : ∀ p, m.valid p = true → ∃ b, m.encode p = ok (.Ok b)
  encode_err : ∀ p, m.valid p = false →
    ∃ e, m.encode p = ok (.Err e) ∧ m.code e = INVALID_DATA

end Interface.TerminalFinalizeEnc
