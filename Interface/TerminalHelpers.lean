/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic
public import Spec.TerminalFinalizePlan
/-!
# Interface of the helpers of `accounting/terminal.rs`

The three helper functions of `programs/engine/src/accounting/terminal.rs` at the program commit
5b65de6c (engine tree 35112c97) that `plan_terminal_finalize_vnext` (:434) calls:
`terminal_fee_quote_e6` (:390), `terminal_claim_exceeds` (:408) and `terminal_next_bad_debt`
(:418), with the signatures Aeneas gives them, and `Refines`: on every input each one returns
(never panics) and reads as its specification of `Spec/TerminalFinalizePlan.lean`
(`terminalFee`, `claimExceeds`, `nextBadDebt`), an `EngineError` read as its code. This file
states the properties; it does not prove them and does not establish what the planner passes.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.TerminalHelpers
open RealSpec.TerminalFinalizePlan

/-- The three helpers as Aeneas extracts them (terminal.rs lines 390 to 431), with the error type
    `E` of the extraction (`EngineError`) and its reading `code` as a number. -/
structure Model where
  E : Type
  code : E → Nat
  terminal_fee_quote_e6 : Std.U128 → Std.U64 → Std.U64 → Std.U16 →
    Result (core.result.Result Std.U64 E)
  terminal_claim_exceeds : Std.U64 → Std.U64 → Std.U128 → Std.U64 → Result Bool
  terminal_next_bad_debt : Bool → Std.U128 → Std.U64 → Std.U64 →
    Result (core.result.Result Std.U64 E)

/-- On every input: `terminal_fee_quote_e6` (haircut `h`, payable credit, locked minimum pnl,
    locked fee rate) returns and reads as `terminalFee`; `terminal_claim_exceeds` (claim, backing,
    `h`, fee claim) returns `claimExceeds`; `terminal_next_bad_debt` (closed pool, `h`, bad debt,
    impairment) returns and reads as `nextBadDebt`. -/
structure Refines (m : Model) : Prop where
  fee : ∀ h payable minPnl bps, Interface.Refines m.code
    (m.terminal_fee_quote_e6 h payable minPnl bps) (·.val)
    (terminalFee h.val payable.val minPnl.val bps.val)
  exceeds : ∀ claim backing h feeClaim,
    m.terminal_claim_exceeds claim backing h feeClaim =
      ok (claimExceeds claim.val backing.val h.val feeClaim.val)
  next_bad_debt : ∀ closed h badDebt impairment, Interface.Refines m.code
    (m.terminal_next_bad_debt closed h badDebt impairment) (·.val)
    (nextBadDebt closed h.val badDebt.val impairment.val)

end Interface.TerminalHelpers
