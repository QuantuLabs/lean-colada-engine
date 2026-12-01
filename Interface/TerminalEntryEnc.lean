/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.TerminalEntry

/-!
# Interface of `candidate_enter_terminal_observation_only_vnext` with its encoder

`candidate_enter_terminal_observation_only_vnext` (`accounting/terminal.rs:4`, programs/engine at
d8a4d29f) with the solvency encoder `MarketSolvencyVNext::encode` (`state/accounts.rs:541`) it
calls, on the account and on the candidate, translated with it. The encoder checks an account
with `validate_intrinsic`, read through its answer (`intrinsic`), then its last joint observation
with `JointObservationVNext::validate_common`, read through its answer (`observation`); it
accepts an account exactly when both pass, and refuses the others with `InvalidAccountData`
(`2^32 + 2`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.TerminalEntryEnc
open RealSpec.TerminalEntryM
open RealSpec.SolvencyCheck (INVALID_DATA)

/-- The models of `Interface.TerminalEntry`, with the answer of `validate_intrinsic` on an account
    (`intrinsic`) and the answer of `validate_common` on its last joint observation
    (`observation`). -/
structure Model extends Interface.TerminalEntry.Model where
  intrinsic : S → Bool
  observation : S → Bool

/-- An account the encoder accepts: `validate_intrinsic` accepts it and `validate_common` accepts
    its last joint observation. -/
def Model.valid (m : Model) (s : m.S) : Bool := m.intrinsic s && m.observation s

/-- What the specification answers on every account and observation: `enter` of
    `Spec/TerminalEntryM.lean` with an encoder that returns, on an account the encoder accepts;
    `InvalidAccountData` on the others. -/
def Model.spec (m : Model) (s : m.S) (t : m.O) : Except Nat Next :=
  if m.valid s then enter (.ok () : Except Nat Unit) (m.sol s) (m.tobs t) else .error INVALID_DATA

/-- What the function returns on `s` and `t` when the specification answers: an error of code `c`;
    or, for the nonce and the revision `n`, the account with the entry's fields written, with the
    nonce and the revision `n`, returned when the encoder accepts it and refused with
    `InvalidAccountData` otherwise. -/
def Model.Final (m : Model) (s : m.S) (t : m.O) (x : Result (core.result.Result m.S m.E)) :
    Except Nat Next → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok n => ∃ a b : Std.U64, a.val = n.nonce ∧ b.val = n.revision ∧
      ((m.valid (m.set s t a b) = true ∧ x = ok (.Ok (m.set s t a b))) ∨
        (m.valid (m.set s t a b) = false ∧ ∃ e, x = ok (.Err e) ∧ m.code e = INVALID_DATA))

/-- The statements: those of `Interface.TerminalEntry`; the encoder returns on every account, with
    bytes on an account it accepts and with `InvalidAccountData` on the others. -/
structure Refines (m : Model) : Prop where
  base : Interface.TerminalEntry.Refines m.toModel
  encode_ok : ∀ s, m.valid s = true → ∃ b, m.encode s = ok (.Ok b)
  encode_err : ∀ s, m.valid s = false →
    ∃ e, m.encode s = ok (.Err e) ∧ m.code e = INVALID_DATA

end Interface.TerminalEntryEnc
