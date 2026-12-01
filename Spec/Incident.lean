/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `candidate_enter_non_oracle_incident_vnext`

Hand specification of `candidate_enter_non_oracle_incident_vnext` (`accounting/liquidation.rs:160`,
programs/engine at the program candidate d8a4d29f), the margin of a market that enters a
non-oracle incident, on integers; nothing here is extracted.

A hand-written model: `Interface.Incident` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.Incident

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The code of `ColadaError::StateVersionMismatch` (35). -/
def STATE_VERSION : Nat := 35
/-- The code of the built-in `ProgramError::InvalidInstructionData` (`2^32 + 1`). -/
def INVALID_IX : Nat := 2 ^ 32 + 1
/-- The code of `ColadaError::OperationSequenceMismatch` (75). -/
def SEQUENCE : Nat := 75
/-- The code of `ColadaError::ProtectiveSettlementNotEligible` (109). -/
def NOT_ELIGIBLE : Nat := 109
/-- The code of `ColadaError::Overflow` (12). -/
def OVERFLOW : Nat := 12

/-- `candidate_enter_non_oracle_incident_vnext`, its answer read as the margin's revision after the
    call: refused with `StateVersionMismatch` when the margin's revision is not the expected one
    (`revOk`), with `InvalidInstructionData` when the slot is 0 or the unix time not positive
    (`slotOk`). When an incident is already active (`active`), the margin as it is, if the market
    is `CloseOnly` or `SafetyOnly` (`closeOrSafety`), else `OperationSequenceMismatch`. Otherwise
    the market must be `Active` with no incident entered before (`fresh`, else
    `OperationSequenceMismatch`), and the solvency account must hold a closeout capacity that makes
    the market eligible (`eligible`, else `ProtectiveSettlementNotEligible`); then the margin with
    the revision plus one (`Overflow` from `2^64 − 1` on), encoded (`enc`: `none` when it encodes,
    `some c` when the encoder refuses with the code `c`). -/
def enter (revOk slotOk active closeOrSafety fresh eligible : Bool) (rev : Nat) (enc : Option Nat) :
    Except Nat Nat :=
  if revOk = false then .error STATE_VERSION
  else if slotOk = false then .error INVALID_IX
  else if active = true then (if closeOrSafety = true then .ok rev else .error SEQUENCE)
  else if fresh = false then .error SEQUENCE
  else if eligible = false then .error NOT_ELIGIBLE
  else if U64_MAX < rev + 1 then .error OVERFLOW
  else match enc with
    | some c => .error c
    | none => .ok (rev + 1)

/-- A successful call had the expected revision, a slot and a positive time; with an incident
    already active it keeps the revision of a `CloseOnly` or `SafetyOnly` market; otherwise the
    market was fresh and eligible, the encoder accepted the new margin, and the revision moves by
    one. -/
theorem enter_ok {revOk slotOk active closeOrSafety fresh eligible : Bool} {rev v : Nat}
    {enc : Option Nat} (h : enter revOk slotOk active closeOrSafety fresh
        eligible rev enc = .ok v) :
    revOk = true ∧ slotOk = true ∧
      ((active = true ∧ closeOrSafety = true ∧ v = rev) ∨
       (active = false ∧ fresh = true ∧ eligible = true ∧ enc = none ∧ v = rev + 1 ∧
         v ≤ U64_MAX)) := by
  unfold enter at h
  cases revOk <;> cases slotOk <;> cases active <;> cases closeOrSafety <;> cases fresh <;>
    cases eligible <;> simp at h
  all_goals first
    | (obtain rfl := h; simp)
    | (split at h
       · cases h
       · split at h
         · cases h
         · cases h; simp; omega)

theorem enter_stale {slotOk active closeOrSafety fresh eligible : Bool} {rev : Nat}
    {enc : Option Nat} :
    enter false slotOk active closeOrSafety fresh eligible rev enc = .error STATE_VERSION := by
  unfold enter; rfl

end RealSpec.Incident
