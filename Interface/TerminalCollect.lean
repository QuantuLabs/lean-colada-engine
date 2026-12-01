/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.TerminalCollect

/-!
# Interface of the terminal collect planner `plan_terminal_collect_vnext`

Interface of the terminal collect planner `plan_terminal_collect_vnext` (accounting/terminal.rs:62),
programs/engine at the program source f1d121a7 (engine tree 7da52968). The accounts (market
margin, market solvency, owner bucket, position) and the plan are abstract, read through readers
into the records of `Spec/LiveClose.lean` and `Spec/TerminalCollect.lean`. What the planner
returns is stated against `Spec/TerminalCollect.lean`, an `EngineError` read as its code
(`Custom(n)` as `n`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.TerminalCollect
open RealSpec.LiveClose
open RealSpec.TerminalCollect

/-- The extracted planner, on abstract accounts read through readers:
    - `margin`: the market margin as `Margin`; `settled`: its lifecycle is `Settled`;
    - `solvency`, `terminal`: the market solvency as `Solvency` and its terminal fields as
      `Terminal`; `bucket`: the owner bucket as `Bucket`; `position`, `tpos`: the position as
      `Position` and its terminal nonce and reward revision as `TPos`;
    - `sameS`, `sameT`, `sameP`: the solvency account, the bucket, the position name the margin's
      market, incarnation, collateral descriptor and descriptor hash; `sameSP`: the position
      names the solvency account's;
    - `plan`: a plan as `Collect`. -/
structure Model where
  E : Type
  code : E → Nat
  Margin : Type
  Solv : Type
  Bucket : Type
  Pos : Type
  Plan : Type
  margin : Margin → RealSpec.OpenAllocation.Margin
  settled : Margin → Bool
  solvency : Solv → Solvency
  terminal : Solv → Terminal
  bucket : Bucket → RealSpec.LiveClose.Bucket
  position : Pos → Position
  tpos : Pos → TPos
  sameS : Margin → Solv → Bool
  sameT : Margin → Bucket → Bool
  sameP : Margin → Pos → Bool
  sameSP : Solv → Pos → Bool
  plan : Plan → Collect
  plan_terminal_collect_vnext : Margin → Solv → Bucket → Pos → Std.I128 → Std.U64 → Std.U8 →
    Result (core.result.Result Plan E)

/-- On every input, `plan_terminal_collect_vnext` returns and reads as `collect` of
    `Spec/TerminalCollect.lean`. The arguments are, in order: the market margin, the market
    solvency, the owner bucket, the position, the owner's signed delta, the closeout price bound
    and the collateral decimals. -/
structure Refines (m : Model) : Prop where
  collect : ∀ g s t p delta price d, Interface.Refines m.code
    (m.plan_terminal_collect_vnext g s t p delta price d) m.plan
    (collect (m.margin g) (m.settled g) (m.solvency s) (m.terminal s) (m.bucket t) (m.position p)
      (m.tpos p) (m.sameS g s) (m.sameT g t) (m.sameP g p) (m.sameSP s p) delta.val price.val
      d.val)

end Interface.TerminalCollect
