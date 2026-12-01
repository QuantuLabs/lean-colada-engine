/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Interface.SettlerExpiry
public import Interface.BucketApply
public import Spec.Incident

/-!
# Interface of the extracted `candidate_enter_non_oracle_incident_vnext`

Interface of the extracted `candidate_enter_non_oracle_incident_vnext`
(`accounting/liquidation.rs:160`, programs/engine at commit d8a4d29f). The market margin account,
the solvency account and the encoder's bytes are abstract. A margin is read through its revision,
its lifecycle, its incident flag and the slot and unix time its incident was entered at, and
through the rest of its fields (`keepI`). The margin encoder is kept opaque at extraction: the
statements read its answer, and assume that it returns.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Incident
open RealSpec.Incident Interface.BucketApply

/-- The lifecycles in which an active incident is kept. -/
def closeOrSafety : Lifecycle → Bool
  | .Unfunded => false
  | .Active => false
  | .CloseOnly => true
  | .SafetyOnly => true
  | .Settled => false
  | .CancelledUnfunded => false
  | .InitialLpPending => false
  | .Closed => false

/-- The extracted function, the margin encoder and their readers. `eligible` is the test that the
    solvency account holds a closeout capacity certificate and that the market is eligible with
    it: the margin and the solvency account name the same market, incarnation, collateral
    descriptor and descriptor hash, the solvency account is `Live`, the certificate is not ready,
    the margin has bad debt, the certificate was taken at the margin's revision and at the solvency
    revision just before the present one, on the solvency account's last joint observation (its
    hash and acceptance slot). `incident g slot ts` is the margin `SafetyOnly`, with the incident
    active, entered at `slot` and `ts`, and the revision plus one (`0` on an overflow). -/
structure Model where
  E : Type
  code : E → Nat
  M : Type
  S : Type
  KM : Type
  Bytes : Type
  rev : M → Std.U64
  status : M → Lifecycle
  active : M → Bool
  enteredSlot : M → Std.U64
  enteredTs : M → Std.I64
  /-- A margin's fields other than its revision, lifecycle, incident flag and incident stamps. -/
  keepI : M → KM
  eligible : M → S → Bool
  incident : M → Std.U64 → Std.I64 → M
  encode : M → Result (core.result.Result Bytes E)
  candidate_enter_non_oracle_incident_vnext :
    M → S → Std.U64 → Std.I64 → Std.U64 → Result (core.result.Result M E)

/-- The market was `Active` with no incident entered before. -/
def Model.fresh (m : Model) (g : m.M) : Bool :=
  decide (m.status g = .Active ∧ (m.enteredSlot g).val = 0 ∧ (m.enteredTs g).val = 0)

/-- The statements: when the encoder returns on every margin, the function returns, and its
    answer, read as the revision of the margin it returns, is `RealSpec.Incident.enter`, with the
    encoder's answer on `incident`; a successful call returns the margin as it is when an incident
    is already active, and `incident` otherwise; `incident` is `SafetyOnly`, active, stamped with
    the slot and time given, and has the margin's other fields. -/
structure Refines (m : Model) : Prop where
  enter : ∀ g s slot ts exp, (∀ x, ∃ r, m.encode x = ok r) →
    Interface.Refines m.code (m.candidate_enter_non_oracle_incident_vnext g s slot ts exp)
      (fun c => (m.rev c).val)
      (enter (decide ((m.rev g).val = exp.val)) (decide (slot.val ≠ 0 ∧ 0 < ts.val)) (m.active g)
        (closeOrSafety (m.status g)) (m.fresh g) (m.eligible g s) (m.rev g).val
        (Interface.SettlerExpiry.encAnswer m.code (m.encode (m.incident g slot ts))))
  enter_same : ∀ g s slot ts exp c, (∀ x, ∃ r, m.encode x = ok r) →
    m.candidate_enter_non_oracle_incident_vnext g s slot ts exp = ok (.Ok c) →
    m.active g = true → c = g
  enter_new : ∀ g s slot ts exp c, (∀ x, ∃ r, m.encode x = ok r) →
    m.candidate_enter_non_oracle_incident_vnext g s slot ts exp = ok (.Ok c) →
    m.active g = false → c = m.incident g slot ts
  incident_reads : ∀ g slot ts, m.status (m.incident g slot ts) = .SafetyOnly ∧
    m.active (m.incident g slot ts) = true ∧ m.enteredSlot (m.incident g slot ts) = slot ∧
    m.enteredTs (m.incident g slot ts) = ts ∧ m.keepI (m.incident g slot ts) = m.keepI g

end Interface.Incident
