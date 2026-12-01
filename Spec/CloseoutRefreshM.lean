/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CloseoutCap

/-!
# Hand specification of `candidate_refresh_closeout_capacity_vnext`

Hand specification of `candidate_refresh_closeout_capacity_vnext` (accounting/liquidation.rs:220)
at the program candidate d8a4d29f: the tests of the two expected revisions and of the link
between the market margin account and the market solvency account; the quote value of the
backing at the collateral's lower price, as `quote_e6_floor_wide` answers (a parameter: its
value or the code of its error), narrowed to 64 bits as `try_u64().unwrap_or(u64::MAX)` reads it,
less the bad debt and floored at 0; then the account unchanged when its certificate already says
so, else the next solvency revision and a fresh certificate. Integers, no extracted code; the
accounts are read through the fields the function reads. The fields the function writes are
stated in `Interface/CloseoutRefresh.lean`. A refusal is the code of its error.

A hand-written model: `Interface.CloseoutRefresh` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace RealSpec.CloseoutRefreshM
open RealSpec.CloseoutCap (narrow U64_MAX)

/-- `StateVersionMismatch`, read through `EngineError::Custom`. -/
def STATE_VERSION_MISMATCH : Nat := 35

/-- `OperationSequenceMismatch`, read through `EngineError::Custom`. -/
def SEQUENCE : Nat := 75

/-- `Overflow`, read through `EngineError::Custom`. -/
def OVERFLOW : Nat := 12

/-- A closeout capacity certificate, the fields the refresh compares: ready or not, the most quote
    it absorbs, the margin and solvency revisions it was accepted at, whether its observation hash
    is the solvency account's last observation hash, and its acceptance slot. -/
structure Cert where
  ready : Bool
  maxAbsorb : Nat
  srcMargin : Nat
  srcSolvency : Nat
  sameHash : Bool
  slot : Nat
  deriving DecidableEq

/-- The fields the refresh reads: the margin account's revision and the revision expected of it,
    the solvency account's revision and the revision expected of it, whether the two accounts are
    linked (the same market, market incarnation, collateral descriptor and descriptor hash),
    whether the solvency account is live, whether its last observation hash is 32 zero bytes, the
    acceptance slot of that observation, the margin account's bad debt, and the certificate the
    solvency account holds. -/
structure In where
  marginRevision : Nat
  expectedMargin : Nat
  solvencyRevision : Nat
  expectedSolvency : Nat
  linked : Bool
  live : Bool
  obsZero : Bool
  obsSlot : Nat
  badDebt : Nat
  cert : Option Cert

/-- The answer: the account unchanged, or the account at the next solvency revision with a fresh
    certificate, ready or not, and the most quote it absorbs. -/
inductive Out where
  | same
  | fresh (ready : Bool) (maxAbsorb : Nat)

/-- The tests before the conversion: `StateVersionMismatch` when a revision is not the one
    expected, `OperationSequenceMismatch` when the accounts are not linked, the solvency account is
    not live or its last observation hash is 32 zero bytes. -/
def checks (i : In) : Except Nat Unit :=
  if i.marginRevision ≠ i.expectedMargin then .error STATE_VERSION_MISMATCH
  else if i.solvencyRevision ≠ i.expectedSolvency then .error STATE_VERSION_MISMATCH
  else if i.linked = false ∨ i.live = false ∨ i.obsZero = true then .error SEQUENCE
  else .ok ()

/-- The account's certificate already says what a fresh one would: accepted at the solvency
    revision before the present one, with the same readiness, maximum `mx`, margin revision,
    observation hash and acceptance slot. -/
def current (i : In) (mx : Nat) : Bool :=
  match i.cert with
  | none => false
  | some c =>
    decide (c.srcSolvency + 1 = i.solvencyRevision) && c.ready == decide (i.badDebt = 0) &&
      decide (c.maxAbsorb = mx) && decide (c.srcMargin = i.marginRevision) && c.sameHash &&
      decide (c.slot = i.obsSlot)

/-- `candidate_refresh_closeout_capacity_vnext`, with `quote` the answer of `quote_e6_floor_wide`
    on the margin's backing atoms, the observation's lower price and the collateral decimals. -/
def refresh (quote : Except Nat Nat) (i : In) : Except Nat Out :=
  match checks i with
  | .error c => .error c
  | .ok _ =>
    match quote with
    | .error c => .error c
    | .ok w =>
      if current i (narrow w - i.badDebt) then .ok .same
      else if 2 ^ 64 ≤ i.solvencyRevision + 1 then .error OVERFLOW
      else .ok (.fresh (decide (i.badDebt = 0)) (narrow w - i.badDebt))

end RealSpec.CloseoutRefreshM
