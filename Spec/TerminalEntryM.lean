/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ValidateLive

/-!
# Hand specification of `candidate_enter_terminal_observation_only_vnext`

Hand specification of `candidate_enter_terminal_observation_only_vnext` (accounting/terminal.rs:4)
at the program candidate d8a4d29f: the live check of `Spec/ValidateLive.lean` on the market
solvency account, the identity shape of the terminal observation and of the account's last
observation, the tests of the terminal fields and of the funding revision, then the next
transition nonce and solvency revision. Integers, no extracted code; the account is read through
the fields the function reads. The fields the function writes are stated in
`Interface/TerminalEntry.lean`. A refusal is the code of its error.

A hand-written model: `Interface.TerminalEntry` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.TerminalEntryM
open RealSpec.SolvencyCheck (INVALID_DATA Obs identityShape)
open RealSpec.ValidateLive (Live validateLive)

/-- `ColadaError::Overflow`, read through `EngineError::Custom`. -/
def OVERFLOW : Nat := 12

/-- The fields of the market solvency account that the entry reads: those of the live check, the
    last joint observation, the four terminal fields, the funding state revision, the transition
    nonce and the solvency revision. -/
structure Sol where
  live : Live
  obs : Obs
  terminalAsset : Nat
  terminalH : Nat
  terminalPLo : Nat
  terminalPHi : Nat
  fundingRevision : Nat
  nonce : Nat
  revision : Nat

/-- The fields of the terminal observation that the entry reads: those of the identity shape and
    the funding revision it represents. -/
structure TObs where
  obs : Obs
  fundingRevision : Nat

/-- The numbers the entry writes: the next transition nonce and the next solvency revision. -/
structure Next where
  nonce : Nat
  revision : Nat

/-- `candidate_enter_terminal_observation_only_vnext` on an account `s` and a terminal observation
    `t`, with `enc` the answer of the account's encoder: the live check; the identity shape of `t`
    and of the account's last observation; refused with `InvalidAccountData` when a terminal field
    is not 0 or when `t` does not represent the account's funding revision; refused with
    `Overflow` when the nonce or the revision is `u64::MAX`; otherwise both plus 1. -/
def enter {B : Type} (enc : Except Nat B) (s : Sol) (t : TObs) : Except Nat Next :=
  match validateLive enc s.live s.obs with
  | .error c => .error c
  | .ok _ =>
    match identityShape t.obs with
    | .error c => .error c
    | .ok _ =>
      match identityShape s.obs with
      | .error c => .error c
      | .ok _ =>
        if s.terminalAsset ≠ 0 ∨ s.terminalH ≠ 0 ∨ s.terminalPLo ≠ 0 ∨ s.terminalPHi ≠ 0 ∨
            t.fundingRevision ≠ s.fundingRevision then .error INVALID_DATA
        else if 2 ^ 64 ≤ s.nonce + 1 then .error OVERFLOW
        else if 2 ^ 64 ≤ s.revision + 1 then .error OVERFLOW
        else .ok ⟨s.nonce + 1, s.revision + 1⟩

end RealSpec.TerminalEntryM
