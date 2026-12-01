/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OpenAllocation
public import Spec.LiveLiability
public import Spec.SolvencyClose
public import Spec.ConvertWideM
public import Interface.Ring

/-!
# Hand specification of the live close planner of `accounting/close.rs`

Hand specification of the live close planner of `accounting/close.rs` (programs/engine at the
program source f1d121a7, engine tree 7da52968), on integers; nothing here is extracted:
`owner_delta_loss_and_gross_credit` (close.rs:259), `live_close_liability` (:279),
`remaining_positive_upper` (:298), `live_positive_atoms_required` (:334),
`live_close_fee_quote_e6` (:374), `plan_live_close` (:41) and `plan_live_close_full` (:6).
A refusal is the code of its error. The functions a close calls are taken with the
specifications already written for them: `validate_position_shape` (`Spec/PositionShape.lean`),
`validate_vault_ledger` (`Spec/OpenAllocation.lean`), `checked_bucket_claim_total`
(`Interface/RingClaim.lean`, restated here word for word), `spend_funded_loss` (`Spec/SolvencyClose.lean`), the conversions
(`Spec/ConvertM.lean`, `Spec/ConvertWideM.lean`), `candidate_remove_live_liability` and
`live_upper` (`Spec/LiveLiability.lean`) and `plan_trader_ring` (`Interface/Ring.lean`).

A hand-written model: `Interface.LiveClose` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.LiveClose
open RealSpec.OpenAllocation (Margin marketFree U64_MAX OVERFLOW PROFILE LEDGER SEQUENCE ALLOCATION)
open RealSpec.LiveLiability (Agg Side Cand Solv liveUpper remove BOUNDS)
open RealSpec.PositionShape (Pos shape UNDERFLOW)
open RealSpec.SolvencyClose (spend)
open RealSpec.ConvertWide (FinalDebitPartition finalDebitPartition)
open ColadaEngineM (MathError PriceBoundsQ64 checkedPriceBounds atomsPayoutFloorWide)
open ColadaEngineM.Convert (tryU64)
open Interface.Ring (Plan plan)

/-- `CollateralConservationViolation`. -/
def CONSERVATION : Nat := 77

/-- The sum of the 50 cells of a ring (as in `Interface/RingClaim.lean`). -/
def cells (ring : Nat → Nat) : Nat := ((List.range 50).map ring).sum

/-- What a side holds: its mature amount plus its 50 cells. -/
def held (s : Interface.Ring.Side) : Nat := s.mature + cells s.ring

/-- `checked_bucket_claim_total` on a bucket with owner side `o` and fee side `f` (as in
    `Interface/RingClaim.lean`): the two mature amounts plus the 100 cells, or `Overflow` (12) when
    that sum is not below `2^64`. -/
def claimTotal (o f : Interface.Ring.Side) : Except Nat Nat :=
  if held o + held f < 2 ^ 64 then .ok (held o + held f) else .error OVERFLOW
/-- `CoverageRefused`. -/
def COVERAGE : Nat := 126

/-- The code `From<MathError>` gives each `MathError`: the number of the `ColadaError` it becomes,
    `InvalidCollateralProfile = 72`, `InvalidOraclePrice = 29`, `Overflow = 12`, `Underflow = 13`
    or `InsufficientBalance = 22`. -/
def mathCode : MathError → Nat
  | .invalidDecimals => 72
  | .zeroPrice => 29
  | .invertedPriceBounds => 29
  | .defaultValueRejected => 12
  | .identityAddressMismatch => 12
  | .outOfEnvelope => 12
  | .u256Overflow => 12
  | .u256Underflow => 13
  | .zeroDenominator => 12
  | .invalidNarrowing => 12
  | .insufficientFreeAtoms => 22

/-- A conversion's answer with its `MathError` read as its code. -/
def mcode {α : Type} : Except MathError α → Except Nat α
  | .ok v => .ok v
  | .error m => .error (mathCode m)

/-- The atoms paid for `quote` at the high price `pHi`, rounded down, below `2^64`:
    `atoms_payout_floor_wide` then `U256::try_u64`. -/
def payout (quote pHi decimals : Nat) : Except MathError Nat := do
  let a ← atomsPayoutFloorWide quote pHi decimals
  tryU64 a

/-- The fields of a market solvency account a live close reads: its aggregates, its side
    aggregates, its funded loss (remaining quote and spent total; `none` without one), whether its
    runtime status is `Live` and its terminal phase `Inactive`, and its revision. -/
structure Solvency where
  agg : Agg
  side : Option Side
  funded : Option (Nat × Nat)
  live : Bool
  inactive : Bool
  rev : Nat

/-- The account as the live liability candidates read it. -/
def Solvency.solv (s : Solvency) : Solv := ⟨s.agg, s.side, s.funded.map Prod.fst, s.live⟩

/-- The fields of a trader bucket a live close reads: its free atoms, its allocated atoms, its count
    of open unsettled positions, its owner side and its fee side (ring, mature amount, cursor,
    maturity slot) and its revision. -/
structure Bucket where
  free : Nat
  allocated : Nat
  count : Nat
  owner : Interface.Ring.Side
  fee : Interface.Ring.Side
  rev : Nat

/-- The fields of a position a live close reads: those of the shape check (`Pos`), its allocated
    atoms, its final nonce, its locked minimum pnl for a fee and its revision. -/
structure Position where
  pos : Pos
  allocated : Nat
  finalNonce : Nat
  minPnl : Nat
  rev : Nat

/-- The plan of a live close (`LiveCloseFullApplyPlan`, close.rs), field by field. -/
structure Close where
  liability : Cand
  backing : Nat
  badDebt : Nat
  claims : Nat
  alloc : Nat
  marginRev : Nat
  free : Nat
  bucketRev : Nat
  ownerRing : Plan
  feeRing : Plan
  finalNonce : Nat
  positionRev : Nat
  solvencyRev : Nat
  loss : Nat
  funded : Option (Nat × Nat)
  gross : Nat
  fee : Nat
  uncovered : Nat
  absorbed : Nat
  debited : Nat
  released : Nat
  required : Nat
  grossClaim : Nat
  ownerClaim : Nat
  feeClaim : Nat
  reward : Nat
  finalized : Bool
  sessionLoss : Nat

/-- `owner_delta_loss_and_gross_credit` (close.rs:259) on the owner's signed delta `d`: `Overflow`
    for `i128::MIN`; a negative delta is a loss of `|d|` (`Overflow` from `2^64`) and no gross
    credit; a positive delta is a gross credit of `d` (`Overflow` from `2^64`) and no loss; zero is
    neither. -/
def lossGross (d : Int) : Except Nat (Nat × Nat) :=
  if d = -2 ^ 127 then .error OVERFLOW
  else if d < 0 then
    if d.natAbs < 2 ^ 64 then .ok (d.natAbs, 0) else .error OVERFLOW
  else if d.toNat < 2 ^ 64 then .ok (0, d.toNat) else .error OVERFLOW

/-- `live_close_liability` (close.rs:279): the candidate given by the caller, when there is one;
    otherwise `candidate_remove_live_liability` of the position. -/
def liability (s : Solv) (same : Bool) (p : Pos) (price : Nat) (index : Int) (o : Option Cand) :
    Except Nat Cand :=
  match o with
  | some c => .ok c
  | none => remove s same p price index

/-- `remaining_positive_upper` (close.rs:298), on a market with a funded loss (`funded`) or not:
    the candidate's upper bound, unless the candidate has side aggregates and the market no funded
    loss; then `live_upper` of the candidate on the long floor base and the short notional of the
    side aggregates, saturating, from which the long notional (the entry notional minus the short
    notional) is taken off (when it is not more) if the short notional is at most the entry
    notional, the bound of the long entry prices is known and at most `price`, and the upper bound
    is not `u64::MAX`. -/
def remainingUpper (funded : Bool) (c : Cand) (price : Nat) (index : Int) : Except Nat Nat :=
  match c.side with
  | none => .ok c.upper
  | some side =>
    if funded then .ok c.upper
    else match liveUpper c.agg side.longBase side.shortNotional price index true with
      | .error e => .error e
      | .ok u =>
        if side.shortNotional ≤ c.agg.entry ∧ side.longEntryMax ≠ 0 ∧ side.longEntryMax ≤ price ∧
            u ≠ U64_MAX then
          .ok (if c.agg.entry - side.shortNotional ≤ u then u - (c.agg.entry - side.shortNotional)
            else u)
        else .ok u

/-- `live_positive_atoms_required` (close.rs:334): 0 without a gross credit; otherwise the atoms
    paid at the high price for the remaining upper bound plus the gross credit, refused with
    `CoverageRefused` when that sum does not fit in 64 bits, when the upper bound is `u64::MAX`,
    when the atoms do not fit in 64 bits or when they are more than the backing after the debit
    (`backing`). -/
def positiveRequired (funded : Bool) (c : Cand) (gross price : Nat) (index : Int)
    (pHi decimals backing : Nat) : Except Nat Nat :=
  if gross = 0 then .ok 0
  else match remainingUpper funded c price index with
    | .error e => .error e
    | .ok u =>
      if 2 ^ 64 ≤ u + gross then .error COVERAGE
      else if u = U64_MAX then .error COVERAGE
      else match atomsPayoutFloorWide (u + gross) pHi decimals with
        | .error m => .error (mathCode m)
        | .ok a =>
          if U64_MAX < a then .error COVERAGE
          else if backing < a then .error COVERAGE
          else .ok a

/-- `live_close_fee_quote_e6` (close.rs:374): with a gross credit of at least the locked minimum
    pnl, the gross credit times the locked fee rate over 10,000, rounded down (`Overflow` from
    `2^64`); otherwise 0. -/
def feeQuote (gross minPnl bps : Nat) : Except Nat Nat :=
  if minPnl ≤ gross then
    if gross * bps / 10000 < 2 ^ 64 then .ok (gross * bps / 10000) else .error OVERFLOW
  else .ok 0

/-- The plan once every check has passed. -/
def closePlan (g : Margin) (s : Solvency) (t : Bucket) (p : Position) (delta : Int)
    (c : Cand) (debit : FinalDebitPartition) (loss gross fee grossClaim feeClaim required : Nat)
    (funded : Option (Nat × Nat)) (fromAlloc : Nat) (ownerRing feeRing : Plan) : Close where
  liability := c
  backing := g.backing + debit.debitedAtoms - grossClaim
  badDebt := g.badDebt
  claims := g.claims + grossClaim
  alloc := g.alloc - p.allocated
  marginRev := g.rev + 1
  free := t.free - (debit.debitedAtoms - fromAlloc) + (p.allocated - fromAlloc)
  bucketRev := t.rev + 1
  ownerRing := ownerRing
  feeRing := feeRing
  finalNonce := p.finalNonce + 1
  positionRev := p.rev + 1
  solvencyRev := s.rev + 1
  loss := loss
  funded := funded
  gross := gross
  fee := fee
  uncovered := debit.uncoveredLossQuoteE6
  absorbed := debit.uncoveredLossQuoteE6
  debited := debit.debitedAtoms
  released := p.allocated - fromAlloc
  required := required
  grossClaim := grossClaim
  ownerClaim := grossClaim - feeClaim
  feeClaim := feeClaim
  reward := 0
  finalized := true
  sessionLoss := if delta < 0 then loss else fee

/-- `plan_live_close` (close.rs:41) of a margin `g` (`closable`: its lifecycle is `Active`,
    `CloseOnly` or `SafetyOnly`), a solvency account `s`, a bucket `t` and a position `p`, on a
    vault holding `vault` raw atoms, with the owner's signed delta `delta`, the closeout price
    bound `price`, the cumulative funding index `index`, the price band `pLo`, `pHi`, the
    collateral decimals, the issue slot, the expected final nonce and, optionally, a live
    liability candidate given by the caller (`o`). `sameS`, `sameT`, `sameP`: the solvency
    account, the bucket, the position name the margin's market, incarnation, collateral descriptor
    and descriptor hash; `sameSP`: the position names the solvency account's. The checks and the
    plan, in the order of the Rust. -/
def close (g : Margin) (closable : Bool) (s : Solvency) (t : Bucket) (p : Position)
    (sameS sameT sameP sameSP : Bool) (vault : Nat) (delta : Int) (price : Nat) (index : Int)
    (pLo pHi decimals issueSlot expected : Nat) (o : Option Cand) : Except Nat Close :=
  if sameS = false then .error PROFILE else
  if sameT = false then .error PROFILE else
  if sameP = false then .error PROFILE else
  if closable = false ∨ s.live = false ∨ s.inactive = false ∨ t.count ≠ 1 ∨
      p.finalNonce ≠ expected then .error SEQUENCE else
  match shape p.pos with
  | .error e => .error e
  | .ok () =>
  if t.allocated ≠ p.allocated ∨ g.alloc < p.allocated then .error ALLOCATION else
  match marketFree g vault with
  | .error e => .error e
  | .ok mf =>
  if mf < t.free then .error LEDGER else
  match claimTotal t.owner t.fee with
  | .error e => .error e
  | .ok total =>
  if g.claims < total then .error CONSERVATION else
  match lossGross delta with
  | .error e => .error e
  | .ok (loss, gross) =>
  match spend s.funded p.allocated p.pos.notional loss gross with
  | none => .error BOUNDS
  | some funded =>
  match checkedPriceBounds pLo pHi with
  | .error m => .error (mathCode m)
  | .ok prices =>
  if U64_MAX < p.allocated + t.free then .error OVERFLOW else
  if vault < p.allocated + t.free then .error CONSERVATION else
  match finalDebitPartition loss prices decimals (p.allocated + t.free) with
  | .error m => .error (mathCode m)
  | .ok debit =>
  let fromAlloc := min debit.debitedAtoms p.allocated
  if debit.debitedAtoms < fromAlloc then .error UNDERFLOW else
  if p.allocated < fromAlloc then .error UNDERFLOW else
  match liability s.solv sameSP p.pos price index o with
  | .error e => .error e
  | .ok c =>
  if U64_MAX < g.backing + debit.debitedAtoms then .error OVERFLOW else
  match positiveRequired s.funded.isSome c gross price index pHi decimals
      (g.backing + debit.debitedAtoms) with
  | .error e => .error e
  | .ok required =>
  match feeQuote gross p.minPnl p.pos.feeBps with
  | .error e => .error e
  | .ok fee =>
  match payout gross pHi decimals with
  | .error m => .error (mathCode m)
  | .ok grossClaim =>
  match payout fee pHi decimals with
  | .error m => .error (mathCode m)
  | .ok feeClaim =>
  if grossClaim < feeClaim then .error UNDERFLOW else
  if g.backing + debit.debitedAtoms < grossClaim then .error COVERAGE else
  if U64_MAX < g.claims + grossClaim then .error OVERFLOW else
  if g.alloc < p.allocated then .error UNDERFLOW else
  if t.free < debit.debitedAtoms - fromAlloc then .error UNDERFLOW else
  if U64_MAX < t.free - (debit.debitedAtoms - fromAlloc) + (p.allocated - fromAlloc) then
    .error OVERFLOW else
  match plan t.owner.ring t.owner.mature t.owner.cursor t.owner.slot issueSlot
      (grossClaim - feeClaim) with
  | .error e => .error e
  | .ok ownerRing =>
  match plan t.fee.ring t.fee.mature t.fee.cursor t.fee.slot issueSlot feeClaim with
  | .error e => .error e
  | .ok feeRing =>
  if U64_MAX < g.rev + 1 then .error OVERFLOW else
  if U64_MAX < t.rev + 1 then .error OVERFLOW else
  if U64_MAX < p.finalNonce + 1 then .error OVERFLOW else
  if U64_MAX < p.rev + 1 then .error OVERFLOW else
  if U64_MAX < s.rev + 1 then .error OVERFLOW else
  .ok (closePlan g s t p delta c debit loss gross fee grossClaim feeClaim required funded fromAlloc
    ownerRing feeRing)

/-- `plan_live_close_full` (close.rs:6): `plan_live_close` without a candidate from the caller. -/
def closeFull (g : Margin) (closable : Bool) (s : Solvency) (t : Bucket) (p : Position)
    (sameS sameT sameP sameSP : Bool) (vault : Nat) (delta : Int) (price : Nat) (index : Int)
    (pLo pHi decimals issueSlot expected : Nat) : Except Nat Close :=
  close g closable s t p sameS sameT sameP sameSP vault delta price index pLo pHi decimals issueSlot
    expected none

end RealSpec.LiveClose
