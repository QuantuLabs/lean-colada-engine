/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.TerminalFinalizePlan

/-!
# Interface of the terminal finalize planner `plan_terminal_finalize_vnext`

Interface of the terminal finalize planner `plan_terminal_finalize_vnext`
(accounting/terminal.rs:434), programs/engine at the program source f1d121a7 (engine tree
7da52968). The accounts (market margin, market solvency, owner bucket, position) and the plan
are abstract, read through readers into the records of `Spec/OpenAllocation.lean`,
`Spec/LiveClose.lean` and `Spec/TerminalFinalizePlan.lean`. What the planner returns is stated
against `Spec/TerminalFinalizePlan.lean`, an `EngineError` read as its code (`Custom(n)` as `n`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.TerminalFinalizePlan
open RealSpec.LiveClose
open RealSpec.TerminalFinalizePlan

/-- The extracted planner, on abstract accounts read through readers:
    - `margin`: the market margin as `Margin`; `settled`: its lifecycle is `Settled`;
    - `terminal`: the market solvency's fields as `TermS`; `bucket`: the owner bucket as
      `Bucket`; `position`: the position's fields as `TermP`;
    - `sameS`: the solvency account names the margin's market, incarnation, collateral descriptor
      and descriptor hash;
    - `plan`: a plan as `Final`. -/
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
  terminal : Solv → TermS
  bucket : Bucket → RealSpec.LiveClose.Bucket
  position : Pos → TermP
  sameS : Margin → Solv → Bool
  plan : Plan → Final
  plan_terminal_finalize_vnext : Margin → Solv → Bucket → Pos → Std.U8 → Std.U64 → Bool →
    Result (core.result.Result Plan E)

/-- On every input, `plan_terminal_finalize_vnext` returns and reads as `finalize` of
    `Spec/TerminalFinalizePlan.lean`. The arguments are, in order: the market margin, the market
    solvency, the owner bucket, the position, the collateral decimals, the issue slot of the claims
    and whether the pool is closed. -/
structure Refines (m : Model) : Prop where
  finalize : ∀ g s t p d issue closed, Interface.Refines m.code
    (m.plan_terminal_finalize_vnext g s t p d issue closed) m.plan
    (finalize (m.margin g) (m.settled g) (m.terminal s) (m.bucket t) (m.position p) (m.sameS g s)
      d.val issue.val closed)

end Interface.TerminalFinalizePlan
