/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.LiveClose
public import Spec.DecreaseM

/-!
# Hand specification of `plan_live_decrease`

Hand specification of `plan_live_decrease` (accounting/close.rs:392) at the program source
f1d121a7 (engine tree 7da52968). A decrease by `reduce` (quote e6) closes a slice of a live
position and keeps the rest open:
- the position is checked and decreased as `decrease` of `Spec/DecreaseM.lean` says (the shape
check, `InvalidArgument` for a reduction of 0 or of at least the absolute size, the overflow
refusals); the rest of the position keeps the allocation less the slice's share
`⌊allocated · reduce / |size|⌋`;
- the program then encodes the resized position; `enc` is the encoder's answer: `none` when it
succeeds, `some c` when it refuses with the code `c`, returned as it is;
- the resized position gives the market's live liability candidate, `resize` of
`Spec/LiveLiability.lean` without a parent cap;
- the slice, whose size is the reduction (with the position's sign), whose notional is the
reduction, with no funding remainder and the share as allocation, in a bucket holding the share
as allocation, is closed as `close` of `Spec/LiveClose.lean` says, with that candidate and the
position's own final nonce.
Integers, no extracted code. A refusal is the code of its error.

A hand-written model: `Interface.LiveDecrease` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.LiveDecrease
open RealSpec.LiveClose
open RealSpec.LiveLiability (Cand resize)
open RealSpec.PositionShape (Pos)
open RealSpec.DecreaseM (Next)

/-- The slice's share of an allocation `allocated` for a reduction `reduce` of a position of
    signed size `size`: `⌊allocated · reduce / |size|⌋`. -/
def share (allocated : Nat) (size : Int) (reduce : Nat) : Nat := allocated * reduce / size.natAbs

/-- The decrease of the position `p` by `reduce`: refused as `decrease` of `Spec/DecreaseM.lean`;
    otherwise the fields it writes and the allocation left to the position. The share and the
    remaining allocation never fail. -/
def resizeOf (p : Position) (reduce : Nat) : Except Nat (Next × Nat) :=
  match RealSpec.DecreaseM.decrease ⟨p.pos, p.rev⟩ reduce with
  | .error c => .error c
  | .ok n => .ok (n, p.allocated - share p.allocated p.pos.size reduce)

/-- The resized position as the live liability reads it: the size, the notional and the funding
    checkpoint and remainder the decrease writes. -/
def resized (p : Pos) (n : Next) : Pos :=
  { p with
    size := n.size
    notional := n.notional
    fundingCheckpoint := n.fundingCheckpoint
    fundingRemainder := n.fundingRemainder }

/-- The slice of `p` that a reduction `reduce` closes: the size `reduce` with the sign of the
    position's, the notional `reduce`, no funding remainder and the share of the allocation; the
    other fields are the position's. -/
def slice (p : Position) (reduce : Nat) : Position :=
  { p with
    pos := { p.pos with
      size := (reduce : Int) * p.pos.size.sign
      notional := reduce
      fundingRemainder := 0 }
    allocated := share p.allocated p.pos.size reduce }

/-- `plan_live_decrease`: the market margin `g` (`closable`: its lifecycle lets a position close),
    the solvency account `s`, the owner bucket `t`, the position `p`, and `sameS`, `sameT`,
    `sameP`, `sameSP` as in `close`; the vault's raw atoms, the reduction, the owner's signed delta
    for the slice, the closeout price bound, the cumulative funding index, the price band, the
    collateral decimals, the issue slot; `enc` the encoder's answer on the resized position. The
    decision is the plan of the slice's close. -/
def decrease (g : RealSpec.OpenAllocation.Margin) (closable : Bool) (s : Solvency) (t : Bucket)
    (p : Position) (sameS sameT sameP sameSP : Bool) (vault reduce : Nat) (delta : Int)
    (price : Nat) (index : Int) (pLo pHi decimals issueSlot : Nat) (enc : Option Nat) :
    Except Nat Close :=
  match resizeOf p reduce with
  | .error c => .error c
  | .ok (n, _) =>
    match enc with
    | some c => .error c
    | none =>
      match resize s.solv sameSP p.pos (resized p.pos n) price index none with
      | .error c => .error c
      | .ok l =>
        close g closable s { t with allocated := share p.allocated p.pos.size reduce }
          (slice p reduce) sameS sameT sameP sameSP vault delta price index pLo pHi decimals
          issueSlot p.finalNonce (some l)

end RealSpec.LiveDecrease
