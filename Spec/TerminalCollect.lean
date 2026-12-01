/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.LiveClose

/-!
# Hand specification of `plan_terminal_collect_vnext`

Hand specification of `plan_terminal_collect_vnext` (accounting/terminal.rs:62) at the program
source f1d121a7 (engine tree 7da52968): the collect of a position in a market whose terminal
phase is collecting. Its steps are those of a live close (`Spec/LiveClose.lean`) without the
claims payout: the bindings, the sequence (the margin `Settled`, the solvency account `Terminal`
and `Collecting` with no terminal values recorded yet, one open unsettled position in the
bucket), the position's shape, the allocation, the vault ledger read at the recognized atoms,
the bucket's claims, the owner's loss and gross credit, the funded loss, the price band of the
solvency account's last joint observation, the final debit of the loss on the atoms the owner
holds (allocated plus free, at most the recognized atoms), the removal of the position from the
market's live liability at the solvency account's cumulative funding index; the gross credit is
added to the terminal positive total, and nothing is paid. Integers, no extracted code. A
refusal is the code of its error.

A hand-written model: `Interface.TerminalCollect` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace RealSpec.TerminalCollect
open RealSpec.LiveClose
open RealSpec.OpenAllocation (Margin marketFree U64_MAX OVERFLOW PROFILE SEQUENCE ALLOCATION)
open RealSpec.LiveLiability (Cand remove BOUNDS)
open RealSpec.PositionShape (shape UNDERFLOW)
open RealSpec.SolvencyClose (spend)
open RealSpec.ConvertWide (FinalDebitPartition finalDebitPartition)
open ColadaEngineM (checkedPriceBounds)

/-- The fields of a solvency account the collect reads besides those of `Solvency`: the runtime
    status is `Terminal`, the terminal phase is `Collecting`, the terminal funding freeze slot,
    the terminal asset, `h`, low and high prices, the low and high collateral prices of the last
    joint observation, the cumulative funding index and the terminal positive total. -/
structure Terminal where
  terminal : Bool
  collecting : Bool
  frozenSlot : Nat
  asset : Nat
  h : Nat
  pLo : Nat
  pHi : Nat
  obsLo : Nat
  obsHi : Nat
  index : Int
  total : Nat

/-- The fields of a position the collect writes besides those of `Position`: its terminal
    transition nonce and its forced close reward revision. -/
structure TPos where
  terminalNonce : Nat
  rewardRev : Nat

/-- The plan of a collect (`TerminalCollectApplyPlanVNext`, terminal.rs), field by field. -/
structure Collect where
  liability : Cand
  backing : Nat
  badDebt : Nat
  alloc : Nat
  marginRev : Nat
  free : Nat
  bucketRev : Nat
  terminalNonce : Nat
  positionRev : Nat
  terminalTotal : Nat
  solvencyRev : Nat
  loss : Nat
  funded : Option (Nat × Nat)
  gross : Nat
  covered : Nat
  uncovered : Nat
  debited : Nat
  released : Nat
  claims : Nat
  rewardRev : Nat
  reward : Nat

/-- The plan of an accepted collect. -/
def collectPlan (g : Margin) (s : Solvency) (ts : Terminal) (t : Bucket) (p : Position)
    (tp : TPos) (c : Cand) (debit : FinalDebitPartition) (loss gross : Nat)
    (funded : Option (Nat × Nat)) (fromAlloc : Nat) : Collect where
  liability := c
  backing := g.backing + debit.debitedAtoms
  badDebt := g.badDebt + debit.uncoveredLossQuoteE6
  alloc := g.alloc - p.allocated
  marginRev := g.rev + 1
  free := t.free - (debit.debitedAtoms - fromAlloc) + (p.allocated - fromAlloc)
  bucketRev := t.rev + 1
  terminalNonce := tp.terminalNonce + 1
  positionRev := p.rev + 1
  terminalTotal := ts.total + gross
  solvencyRev := s.rev + 1
  loss := loss
  funded := funded
  gross := gross
  covered := debit.coveredLossQuoteE6
  uncovered := debit.uncoveredLossQuoteE6
  debited := debit.debitedAtoms
  released := p.allocated - fromAlloc
  claims := g.claims
  rewardRev := tp.rewardRev
  reward := 0

/-- `plan_terminal_collect_vnext`: the market margin `g` (`settled`: its lifecycle is `Settled`),
    the solvency account `s` with its terminal fields `ts`, the owner bucket `t`, the position `p`
    with its fields `tp`; `sameS`, `sameT`, `sameP`: the solvency account, the bucket and the
    position name the margin's market, incarnation, collateral descriptor and descriptor hash;
    `sameSP`: the position names the solvency account's; the owner's signed delta, the closeout
    price bound and the collateral decimals. -/
def collect (g : Margin) (settled : Bool) (s : Solvency) (ts : Terminal) (t : Bucket)
    (p : Position) (tp : TPos) (sameS sameT sameP sameSP : Bool) (delta : Int)
    (price decimals : Nat) : Except Nat Collect :=
  if sameS = false then .error PROFILE else
  if sameT = false then .error PROFILE else
  if sameP = false then .error PROFILE else
  if settled = false ∨ ts.terminal = false ∨ ts.collecting = false ∨ ts.frozenSlot ≠ 0 ∨
      ts.asset ≠ 0 ∨ ts.h ≠ 0 ∨ ts.pLo ≠ 0 ∨ ts.pHi ≠ 0 ∨ t.count ≠ 1 then .error SEQUENCE else
  match shape p.pos with
  | .error e => .error e
  | .ok () =>
  if t.allocated ≠ p.allocated ∨ g.alloc < p.allocated then .error ALLOCATION else
  match marketFree g g.recognized with
  | .error e => .error e
  | .ok mf =>
  if mf < t.free then .error CONSERVATION else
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
  match checkedPriceBounds ts.obsLo ts.obsHi with
  | .error m => .error (mathCode m)
  | .ok prices =>
  if U64_MAX < p.allocated + t.free then .error OVERFLOW else
  if g.recognized < p.allocated + t.free then .error CONSERVATION else
  match finalDebitPartition loss prices decimals (p.allocated + t.free) with
  | .error m => .error (mathCode m)
  | .ok debit =>
  let fromAlloc := min debit.debitedAtoms p.allocated
  if debit.debitedAtoms < fromAlloc then .error UNDERFLOW else
  if p.allocated < fromAlloc then .error UNDERFLOW else
  match remove s.solv sameSP p.pos price ts.index with
  | .error e => .error e
  | .ok c =>
  if U64_MAX < g.backing + debit.debitedAtoms then .error OVERFLOW else
  if U64_MAX < g.badDebt + debit.uncoveredLossQuoteE6 then .error OVERFLOW else
  if g.alloc < p.allocated then .error UNDERFLOW else
  if t.free < debit.debitedAtoms - fromAlloc then .error UNDERFLOW else
  if U64_MAX < t.free - (debit.debitedAtoms - fromAlloc) + (p.allocated - fromAlloc) then
    .error OVERFLOW else
  if U64_MAX < ts.total + gross then .error OVERFLOW else
  if U64_MAX < g.rev + 1 then .error OVERFLOW else
  if U64_MAX < t.rev + 1 then .error OVERFLOW else
  if U64_MAX < tp.terminalNonce + 1 then .error OVERFLOW else
  if U64_MAX < p.rev + 1 then .error OVERFLOW else
  if U64_MAX < s.rev + 1 then .error OVERFLOW else
  .ok (collectPlan g s ts t p tp c debit loss gross funded fromAlloc)

end RealSpec.TerminalCollect
