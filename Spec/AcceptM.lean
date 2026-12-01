/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FundingAccrualM
public import Spec.SolvencyEncodes

/-!
# Hand specification of `candidate_accept_joint_observation_secure_vnext`

Hand specification of `candidate_accept_joint_observation_secure_vnext`
(accounting/solvency.rs:130) at the program candidate d8a4d29f. In the order of the Rust:
`InvalidAccountData` when exactly one of the next and the current secure references is set; the
check of the solvency account (`validateLive`, on the encoder's answer for the account); the
shape of the live liability candidate (`liabilityShape`); the identity shape of the observation,
then of the account's last joint observation; `Overflow` when the funding changed and the
account's funding revision is `u64::MAX`; `StateVersionMismatch` when a test of the funding
candidate fails (`fundingOk`). Then whether the candidate account encodes to the bytes of the
account (`encodesTo`, on the encoder's answer for the candidate): no write for an observation
that changes no byte, otherwise a commit with the solvency revision plus one (`Overflow` at
`u64::MAX`). Integers, no extracted code; the answers of the encoder are parameters, and the
fields the candidate takes are stated in `Interface/Accept.lean`. A refusal is the code of its
error.

`Step` is the decision before the Rust's last call, `candidate.encode()?` on the revised candidate
(solvency.rs:187): that call is composed in `Interface.AcceptEnc.Model.Final`, which gives the
commit when the encoder accepts the revised account and `InvalidAccountData` otherwise.
-/

@[expose] public section

namespace RealSpec.AcceptM
open RealSpec.SolvencyCheck
open RealSpec.ValidateLive (Live validateLive)
open RealSpec.SolvencyEncodes (encodesTo)
open RealSpec.FundingAccrualM (inRange)

/-- The fields the acceptance reads: whether the next and the current secure references are set;
    the solvency account as `validateLive` reads it and its last joint observation; the
    observation; the live liability candidate (floor base, entry notional, funding product, count,
    open liability upper bound); the account's funding revision, last accrual slot, cumulative
    index and pre-division remainder; the funding candidate; the observation's represented funding
    revision and acceptance slot; whether the commit kind is `Observe`; and the account's solvency
    revision. -/
structure In where
  secureNext : Bool
  secureCur : Bool
  live : Live
  last : Obs
  obs : Obs
  base : Nat
  entry : Nat
  funding : Nat
  count : Nat
  upper : Nat
  fundingRevision : Nat
  accrualSlot : Nat
  index : Int
  remainder : Int
  f : Fund
  represented : Nat
  acceptance : Nat
  observe : Bool
  revision : Nat

/-- The funding revision the candidate must carry: the account's plus one when the funding
    changed, the account's otherwise. -/
def target (i : In) : Nat := if i.f.changed = true then i.fundingRevision + 1 else i.fundingRevision

/-- The tests of the funding candidate, in the order of the Rust: its revision is the target; its
    accrual slot is not before the account's; unchanged, its index, slot and remainder are the
    account's; changed, its slot is not the account's; its remainder is within `±8999`; the
    observation represents its revision and was accepted at its slot. -/
def fundingOk (i : In) : Bool :=
  decide (i.f.revision = target i) && decide (i.accrualSlot ≤ i.f.accrualSlot) &&
    (i.f.changed || (decide (i.f.index = i.index) && decide (i.f.accrualSlot = i.accrualSlot) &&
      decide (i.f.remainder = i.remainder))) &&
    (!i.f.changed || !decide (i.f.accrualSlot = i.accrualSlot)) && inRange i.f.remainder &&
    decide (i.represented = i.f.revision) && decide (i.acceptance = i.f.accrualSlot)

/-- What the acceptance decides before the final `candidate.encode()?` (solvency.rs:187): no
    write, or a commit with this solvency revision. The final encode of the revised candidate is
    composed in `Interface.AcceptEnc.Model.Final`. -/
inductive Step where
  | noWrite
  | commit (revision : Nat)

/-- After the checks: `Overflow` when the funding changed and the account's funding revision is
    `u64::MAX`; `StateVersionMismatch` when a test of the funding candidate fails; the refusal of
    the encoder on the candidate; no write for an observation whose candidate encodes to the
    account's bytes; otherwise a commit with the solvency revision plus one (`Overflow` at
    `u64::MAX`), before the final encode of the revised candidate
    (`Interface.AcceptEnc.Model.Final`). -/
def tail {B : Type} [DecidableEq B] (e2 : Except Nat B) (bytes : B) (i : In) : Except Nat Step :=
  if i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1 then .error OVERFLOW
  else if fundingOk i = false then .error STATE_VERSION
  else match encodesTo e2 bytes with
    | .error c => .error c
    | .ok unchanged =>
      if i.observe = true ∧ unchanged = true then .ok .noWrite
      else if 2 ^ 64 ≤ i.revision + 1 then .error OVERFLOW
      else .ok (.commit (i.revision + 1))

/-- The acceptance on the encoder's answers `e1` for the account and `e2` for the candidate, up to
    the decision before the final `candidate.encode()?`; `Interface.AcceptEnc.Model.Final` gives
    what the function returns with that last call. -/
def accept {B : Type} [DecidableEq B] (e1 e2 : Except Nat B) (i : In) : Except Nat Step :=
  if i.secureNext ≠ i.secureCur then .error INVALID_DATA
  else match validateLive e1 i.live i.last with
  | .error c => .error c
  | .ok bytes =>
    match liabilityShape i.base i.entry i.funding i.count i.upper with
    | .error c => .error c
    | .ok () =>
      match identityShape i.obs with
      | .error c => .error c
      | .ok () =>
        match identityShape i.last with
        | .error c => .error c
        | .ok () => tail e2 bytes i

end RealSpec.AcceptM
