/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.LiveClose
public import Spec.LiveDecrease

/-!
# Interface of the live decrease planner `plan_live_decrease`

Interface of the live decrease planner `plan_live_decrease` (accounting/close.rs:392), programs/
engine at the program source f1d121a7 (engine tree 7da52968), on the accounts of a live close
model (`Interface/LiveClose.lean`). Between the decrease of the position and the resizing of the
market's live liability the program encodes the resized position with `PositionVNext::encode`,
a function outside the extraction: `encodes p reduce enc` says that the encoder answers `enc` on
the position `p` resized by `reduce` (`none`: it succeeds; `some c`: it refuses with the code
`c`), whenever the decrease reaches the encoding. What the planner returns is stated against
`Spec/LiveDecrease.lean`, an `EngineError` read as its code (`Custom(n)` as `n`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.LiveDecrease

/-- The extracted `plan_live_decrease` on the accounts of a live close model, with the encoder's
    answers `encodes`. -/
structure Model extends Interface.LiveClose.Model where
  encodes : Pos → Std.U64 → Option Nat → Prop
  plan_live_decrease : Margin → Solv → Bucket → Pos → Std.U64 → Std.U64 → Std.I128 → Std.U64 →
    Std.I128 → Std.U128 → Std.U128 → Std.U8 → Std.U64 → Result (core.result.Result Dec E)

/-- On every input on which the encoder answers `enc`, `plan_live_decrease` returns and reads as
    `decrease` of `Spec/LiveDecrease.lean`. The arguments are, in order: the market margin, the
    market solvency, the owner bucket, the position, the vault's raw atoms, the reduction (quote
    e6), the owner's signed delta for the slice, the closeout price bound, the cumulative funding
    index, the price band, the collateral decimals and the issue slot. -/
structure Refines (m : Model) : Prop where
  decrease : ∀ g s t p vault reduce delta price index pLo pHi d issue enc, m.encodes p reduce enc →
    Interface.Refines m.code
      (m.plan_live_decrease g s t p vault reduce delta price index pLo pHi d issue) m.plan
      (RealSpec.LiveDecrease.decrease (m.margin g) (m.closable g) (m.solvency s) (m.bucket t)
        (m.position p) (m.sameS g s) (m.sameT g t) (m.sameP g p) (m.sameSP s p) vault.val
        reduce.val delta.val price.val index.val pLo.val pHi.val d.val issue.val enc)

end Interface.LiveDecrease
