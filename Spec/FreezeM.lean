/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FreezeCoreM

/-!
# Hand specification of `candidate_freeze_terminal_coverage_vnext`

Hand specification of `candidate_freeze_terminal_coverage_vnext` (accounting/terminal.rs:285) at
the program candidate d8a4d29f: tests on the trader's owner bucket and position, then the freeze
of `Spec/FreezeCoreM.lean`. The bucket holds no allocated atoms and no open unsettled position;
the position holds no size, entry price, entry notional, funding checkpoint, funding remainder or
allocated atoms, and it is collected or finalized, or initialized with nothing written (no PnL
remainder, locked fee, locked minimum PnL for the fee, terminal gross credit, open, final or
terminal transition nonce, trading session, authorization lane, lane sequence or lane id). A
failed test is refused with `OperationSequenceMismatch`, before the link and the seventeen tests
of the freeze; otherwise the answer is the freeze's. Integers, no extracted code; the bucket and
the position are read through the fields the function reads.
-/

@[expose] public section

namespace RealSpec.FreezeM
open RealSpec.FreezeCoreM

/-- The fields the wrapper reads: of the bucket, its allocated atoms and its open unsettled count;
    of the position, its size, entry price, entry notional, funding checkpoint and remainder and
    allocated atoms, whether it is initialized, whether it is collected or finalized, and the
    twelve fields of an initialized position with nothing written (for the trading session and
    the authorization lane, whether all their bytes are 0). -/
structure Pos where
  bucketAllocated : Nat
  bucketOpen : Nat
  size : Int
  entryPrice : Nat
  entryNotional : Nat
  fundingCheckpoint : Int
  fundingRemainder : Int
  allocated : Nat
  initialized : Bool
  collectedOrFinalized : Bool
  pnlRemainder : Int
  lockedFee : Nat
  lockedMin : Nat
  grossCredit : Nat
  openNonce : Nat
  finalNonce : Nat
  terminalNonce : Nat
  sessionZero : Bool
  laneZero : Bool
  laneSequence : Nat
  laneId : Nat

/-- An initialized position with nothing written (`pristine_initialized`), in the order of the
    Rust. -/
def pristine (p : Pos) : Bool :=
  p.initialized && decide (p.pnlRemainder = 0) && decide (p.lockedFee = 0) &&
    decide (p.lockedMin = 0) && decide (p.grossCredit = 0) && decide (p.openNonce = 0) &&
    decide (p.finalNonce = 0) && decide (p.terminalNonce = 0) && p.sessionZero && p.laneZero &&
    decide (p.laneSequence = 0) && decide (p.laneId = 0)

/-- The tests on the bucket and the position, in the order of the Rust. -/
def shape (p : Pos) : Bool :=
  decide (p.bucketAllocated = 0) && decide (p.bucketOpen = 0) && decide (p.size = 0) &&
    decide (p.entryPrice = 0) && decide (p.entryNotional = 0) &&
    decide (p.fundingCheckpoint = 0) && decide (p.fundingRemainder = 0) &&
    decide (p.allocated = 0) && (pristine p || p.collectedOrFinalized)

/-- The wrapper: `OperationSequenceMismatch` when the bucket or the position fails a test,
    otherwise the freeze on the answer of the conversion and the fields of the two accounts. -/
def freezeW (quote : Except Nat Nat) (p : Pos) (i : In) : Except Nat Out :=
  if shape p = false then .error SEQUENCE else freeze quote i

end RealSpec.FreezeM
