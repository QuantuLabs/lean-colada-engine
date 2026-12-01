/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.TerminalEntryM

/-!
# Interface of the extracted `candidate_enter_terminal_observation_only_vnext`

Interface of the extracted `candidate_enter_terminal_observation_only_vnext`
(`accounting/terminal.rs:4`, programs/engine at commit d8a4d29f). The solvency account and the
joint observation are abstract: an account is read through the fields the entry reads (`sol`), an
observation through the fields the entry reads (`tobs`), and `set s t a b` is the account `s`
with the fields the entry writes: the terminal status, the collecting phase, the transition nonce
`a`, the solvency revision `b`, the last joint observation `t` and no closeout capacity. The
encoder `MarketSolvencyVNext::encode`, which the live check calls before anything else and which
encodes the candidate, is kept opaque at extraction: the equality assumes that it returns on the
account and reads its answer; `encodes` states that when the entry returns, so has the encoder.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.TerminalEntry
open RealSpec.TerminalEntryM

/-- The extracted function, the encoder and their readers, with an abstract `EngineError` `E` read
    through `code`, an abstract account `S`, an abstract observation `O` and the encoder's bytes
    `B`. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  O : Type
  B : Type
  sol : S → Sol
  tobs : O → TObs
  set : S → O → Std.U64 → Std.U64 → S
  encode : S → Result (core.result.Result B E)
  candidate_enter_terminal_observation_only_vnext : S → O → Result (core.result.Result S E)

/-- An answer of the encoder: the bytes it writes, or the code of its error. -/
def Model.encR (m : Model) : core.result.Result m.B m.E → Except Nat m.B
  | .Ok v => .ok v
  | .Err e => .error (m.code e)

/-- The candidate `c` after its encoding: `c` when the encoder answers `Ok`, the encoder's error
    when it answers `Err`. -/
def Model.encThen (m : Model) (c : m.S) : Result (core.result.Result m.S m.E) := do
  let x ← m.encode c
  match x with
  | .Ok _ => ok (.Ok c)
  | .Err e => ok (.Err e)

/-- What the function returns on `s` and `t` when the specification answers: an error of code `c`;
    or, for the nonce and the revision `n`, the account with the entry's fields written, with the
    nonce and the revision `n`, after its encoding. -/
def Model.Answer (m : Model) (s : m.S) (t : m.O) (x : Result (core.result.Result m.S m.E)) :
    Except Nat Next → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok n => ∃ a b : Std.U64, a.val = n.nonce ∧ b.val = n.revision ∧
      x = m.encThen (m.set s t a b)

/-- The statements: `set` writes a status that is not live, the observation, the nonce and the
    revision it is given, and keeps the terminal fields and the funding revision; when the entry
    returns, the encoder has returned on the account; and when the encoder returns `y`, the
    function is `enter` of the encoder's answer, the account and the observation. -/
structure Refines (m : Model) : Prop where
  set_reads : ∀ s t a b, (m.sol (m.set s t a b)).live.live = false ∧
    (m.sol (m.set s t a b)).obs = (m.tobs t).obs ∧
    (m.sol (m.set s t a b)).nonce = a.val ∧ (m.sol (m.set s t a b)).revision = b.val ∧
    (m.sol (m.set s t a b)).terminalAsset = (m.sol s).terminalAsset ∧
    (m.sol (m.set s t a b)).terminalH = (m.sol s).terminalH ∧
    (m.sol (m.set s t a b)).terminalPLo = (m.sol s).terminalPLo ∧
    (m.sol (m.set s t a b)).terminalPHi = (m.sol s).terminalPHi ∧
    (m.sol (m.set s t a b)).fundingRevision = (m.sol s).fundingRevision
  encodes : ∀ s t r, m.candidate_enter_terminal_observation_only_vnext s t = ok r →
    ∃ y, m.encode s = ok y
  entry : ∀ s t y, m.encode s = ok y →
    m.Answer s t (m.candidate_enter_terminal_observation_only_vnext s t)
      (enter (m.encR y) (m.sol s) (m.tobs t))

end Interface.TerminalEntry
