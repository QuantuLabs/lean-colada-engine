/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.LiveClose

/-!
# Hand specification of `plan_terminal_finalize_vnext`

Hand specification of `plan_terminal_finalize_vnext` (accounting/terminal.rs:434) at the program
source f1d121a7 (engine tree 7da52968): the payout of a collected position once the market's
terminal claims are ready. The binding of the solvency account to the margin; the sequence (the
margin `Settled`; the solvency account `Terminal` and `ClaimsReady`, its funding frozen, a
terminal price band, `h` at most `2^64`, no position obligation and no open positive liability
left; a bucket with nothing allocated and no open position; the position `Collected` and
emptied, without trading session or authorization lane, its gross credit at most the terminal
positive total); the vault ledger read at the recognized atoms; the bucket's claims; the payable
credit `gross * h / 2^64`; its fee (`terminal_fee_quote_e6`, :390); the claim and the fee claim
in atoms at the terminal high price, the owner's claim; the claim's coverage
(`terminal_claim_exceeds`, :408); the impairment, the gross credit less the claim's quote value
(at most the payable credit), and the bad debt (`terminal_next_bad_debt`, :418); the owner's and
the fee rings. Integers, no extracted code. A refusal is the code of its error. The functions a
finalize calls are taken with the specifications already written for them:
`validate_vault_ledger` (`Spec/OpenAllocation.lean`), `checked_bucket_claim_total`, the fee and
the payout (`Spec/LiveClose.lean`), `quote_e6_floor_wide` (`Spec/ConvertM.lean`) and
`plan_trader_ring` (`Interface/Ring.lean`).

A hand-written model: `Interface.TerminalFinalizePlan` states the equality of the extracted
functions with it.
-/

@[expose] public section

namespace RealSpec.TerminalFinalizePlan
open RealSpec.LiveClose
open RealSpec.OpenAllocation (Margin marketFree U64_MAX OVERFLOW PROFILE SEQUENCE)
open RealSpec.PositionShape (UNDERFLOW)
open ColadaEngineM (quoteE6FloorWide)
open Interface.Ring (Plan plan)

/-- `Q64`: `h` at `2^64` is a payout without haircut. -/
def Q64 : Nat := 2 ^ 64

/-- The fields of a solvency account the finalize reads: the runtime status is `Terminal`, the
    terminal phase is `ClaimsReady`, the terminal funding freeze slot, the terminal low and high
    prices and `h`, the count of position obligations, the open positive liability upper bound,
    the terminal positive total and the revision. -/
structure TermS where
  terminal : Bool
  ready : Bool
  frozenSlot : Nat
  pLo : Nat
  pHi : Nat
  h : Nat
  obligations : Nat
  openUpper : Nat
  total : Nat
  rev : Nat

/-- The fields of a position the finalize reads: the status is `Collected`, the signed size, the
    entry price, the entry notional, the pnl remainder, the funding checkpoint and remainder, the
    allocated atoms, whether the trading session and the authorization lane are all zero, the
    authorization lane's sequence and id, the terminal gross credit, the locked minimum pnl for a
    fee and the locked fee rate, the final nonce and the revision. -/
structure TermP where
  collected : Bool
  size : Int
  entryPrice : Nat
  notional : Nat
  pnlRemainder : Int
  fundingCheckpoint : Int
  fundingRemainder : Int
  allocated : Nat
  noSession : Bool
  noLane : Bool
  laneSeq : Nat
  laneId : Nat
  gross : Nat
  minPnl : Nat
  feeBps : Nat
  finalNonce : Nat
  rev : Nat

/-- The plan of a finalize (`TerminalFinalizeApplyPlanVNext`, accounting/mod.rs:244), field by
    field. -/
structure Final where
  backing : Nat
  badDebt : Nat
  claims : Nat
  marginRev : Nat
  bucketRev : Nat
  ownerRing : Plan
  feeRing : Plan
  finalNonce : Nat
  positionRev : Nat
  terminalTotal : Nat
  solvencyRev : Nat
  payable : Nat
  fee : Nat
  claim : Nat
  ownerClaim : Nat
  feeClaim : Nat
  impairment : Nat
  reward : Nat

/-- `terminal_fee_quote_e6` (terminal.rs:390): with `h` at `2^64`, the fee of a live close
    (`feeQuote`) on the payable credit; otherwise 0. -/
def terminalFee (h payable minPnl bps : Nat) : Except Nat Nat :=
  if h = Q64 then feeQuote payable minPnl bps else .ok 0

/-- `terminal_claim_exceeds` (terminal.rs:408): the claim exceeds the backing, or a fee claim is
    left under a haircut (`h` below `2^64`). -/
def claimExceeds (claim backing h feeClaim : Nat) : Bool :=
  decide (backing < claim) || (decide (h < Q64) && decide (feeClaim ≠ 0))

/-- `terminal_next_bad_debt` (terminal.rs:418): a closed pool paid without haircut keeps its bad
    debt; otherwise the impairment is added to it (`Overflow` from `2^64`). -/
def nextBadDebt (closed : Bool) (h badDebt impairment : Nat) : Except Nat Nat :=
  if closed = true ∧ h = Q64 then .ok badDebt else
  if U64_MAX < badDebt + impairment then .error OVERFLOW else .ok (badDebt + impairment)

/-- The quote value counted for the claim: the answer `q` of `quote_e6_floor_wide`, `u64::MAX`
    from `2^64` (`try_u64` then `unwrap_or`), at most the payable credit. -/
def atomized (q payable : Nat) : Nat := min (if q < 2 ^ 64 then q else U64_MAX) payable

/-- The plan once every check has passed. -/
def finalPlan (g : Margin) (ts : TermS) (t : Bucket) (p : TermP)
    (badDebt payable fee claim feeClaim impairment : Nat) (ownerRing feeRing : Plan) : Final where
  backing := g.backing - claim
  badDebt := badDebt
  claims := g.claims + claim
  marginRev := g.rev + 1
  bucketRev := t.rev + 1
  ownerRing := ownerRing
  feeRing := feeRing
  finalNonce := p.finalNonce + 1
  positionRev := p.rev + 1
  terminalTotal := ts.total - p.gross
  solvencyRev := ts.rev + 1
  payable := payable
  fee := fee
  claim := claim
  ownerClaim := claim - feeClaim
  feeClaim := feeClaim
  impairment := impairment
  reward := 0

/-- `plan_terminal_finalize_vnext`: the market margin `g` (`settled`: its lifecycle is
    `Settled`), the solvency account's fields `ts`, the owner bucket `t`, the position's fields
    `p`; `sameS`: the solvency account names the margin's market, incarnation, collateral
    descriptor and descriptor hash; the collateral decimals, the issue slot of the claims and
    whether the pool is closed. -/
def finalize (g : Margin) (settled : Bool) (ts : TermS) (t : Bucket) (p : TermP) (sameS : Bool)
    (decimals issueSlot : Nat) (closed : Bool) : Except Nat Final :=
  if sameS = false then .error PROFILE else
  if settled = false ∨ ts.terminal = false ∨ ts.ready = false ∨ ts.frozenSlot = 0 ∨
      ts.pLo = 0 ∨ ts.pHi < ts.pLo ∨ Q64 < ts.h ∨ ts.obligations ≠ 0 ∨ ts.openUpper ≠ 0 ∨
      t.allocated ≠ 0 ∨ t.count ≠ 0 ∨ p.collected = false ∨ p.size ≠ 0 ∨ p.entryPrice ≠ 0 ∨
      p.notional ≠ 0 ∨ p.pnlRemainder ≠ 0 ∨ p.fundingCheckpoint ≠ 0 ∨
      p.fundingRemainder ≠ 0 ∨ p.allocated ≠ 0 ∨ p.noSession = false ∨ p.noLane = false ∨
      p.laneSeq ≠ 0 ∨ p.laneId ≠ 0 ∨ ts.total < p.gross then .error SEQUENCE else
  match marketFree g g.recognized with
  | .error e => .error e
  | .ok _ =>
  match claimTotal t.owner t.fee with
  | .error e => .error e
  | .ok total =>
  if g.claims < total then .error CONSERVATION else
  if U64_MAX < p.gross * ts.h / Q64 then .error OVERFLOW else
  match terminalFee ts.h (p.gross * ts.h / Q64) p.minPnl p.feeBps with
  | .error e => .error e
  | .ok fee =>
  match payout (p.gross * ts.h / Q64) ts.pHi decimals with
  | .error m => .error (mathCode m)
  | .ok claim =>
  match payout fee ts.pHi decimals with
  | .error m => .error (mathCode m)
  | .ok feeClaim =>
  if claim < feeClaim then .error UNDERFLOW else
  if claimExceeds claim g.backing ts.h feeClaim then .error CONSERVATION else
  match quoteE6FloorWide claim ts.pHi decimals with
  | .error m => .error (mathCode m)
  | .ok q =>
  if p.gross < atomized q (p.gross * ts.h / Q64) then .error UNDERFLOW else
  if g.backing < claim then .error UNDERFLOW else
  match nextBadDebt closed ts.h g.badDebt (p.gross - atomized q (p.gross * ts.h / Q64)) with
  | .error e => .error e
  | .ok badDebt =>
  if U64_MAX < g.claims + claim then .error OVERFLOW else
  if U64_MAX < g.rev + 1 then .error OVERFLOW else
  if U64_MAX < t.rev + 1 then .error OVERFLOW else
  match plan t.owner.ring t.owner.mature t.owner.cursor t.owner.slot issueSlot
      (claim - feeClaim) with
  | .error e => .error e
  | .ok ownerRing =>
  match plan t.fee.ring t.fee.mature t.fee.cursor t.fee.slot issueSlot feeClaim with
  | .error e => .error e
  | .ok feeRing =>
  if U64_MAX < p.finalNonce + 1 then .error OVERFLOW else
  if U64_MAX < p.rev + 1 then .error OVERFLOW else
  if ts.total < p.gross then .error UNDERFLOW else
  if U64_MAX < ts.rev + 1 then .error OVERFLOW else
  .ok (finalPlan g ts t p badDebt (p.gross * ts.h / Q64) fee claim feeClaim
    (p.gross - atomized q (p.gross * ts.h / Q64)) ownerRing feeRing)

end RealSpec.TerminalFinalizePlan
