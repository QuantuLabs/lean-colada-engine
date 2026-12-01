/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic
public import Spec.LiveClose
/-!
# Interface of the helpers of `accounting/close.rs`

The five helper functions of `programs/engine/src/accounting/close.rs` at the program commit
5b65de6c (engine tree 35112c97) that the live close planners call:
`owner_delta_loss_and_gross_credit` (:259), `live_close_liability` (:279),
`remaining_positive_upper` (:298), `live_positive_atoms_required` (:334) and
`live_close_fee_quote_e6` (:374), with the signatures Aeneas gives them, and `Refines`: on every
input each one returns (never panics) and reads as its specification of `Spec/LiveClose.lean`
(`lossGross`, `liability`, `remainingUpper`, `positiveRequired`, `feeQuote`), an `EngineError`
read as its code. The market solvency, the position and the live liability candidate are
abstract, read through readers into the records of `Spec/LiveClose.lean`. The statements are
those of `Interface.LiveClose.Refines` for these five functions, without the planners. This file
states the properties; it does not prove them and does not establish what the planners pass.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CloseHelpers
open RealSpec.LiveClose
open RealSpec.LiveLiability (Cand)

/-- The five helpers as Aeneas extracts them, on abstract accounts read through readers:
    `solvency` and `position` read the market solvency and the position as `Solvency` and
    `Position`; `sameSP` says the position names the solvency account's; `cand` reads a live
    liability candidate as `Cand`. `E` is the error type of the extraction (`EngineError`) and
    `code` its reading as a number. -/
structure Model where
  E : Type
  code : E → Nat
  Solv : Type
  Pos : Type
  Cnd : Type
  solvency : Solv → Solvency
  position : Pos → Position
  sameSP : Solv → Pos → Bool
  cand : Cnd → Cand
  owner_delta_loss_and_gross_credit : Std.I128 →
    Result (core.result.Result (Std.U64 × Std.U64) E)
  live_close_liability : Solv → Pos → Std.U64 → Std.I128 → Option Cnd →
    Result (core.result.Result Cnd E)
  remaining_positive_upper : Solv → Cnd → Std.U64 → Std.I128 →
    Result (core.result.Result Std.U64 E)
  live_positive_atoms_required : Solv → Cnd → Std.U64 → Std.U64 → Std.I128 → Std.U128 →
    Std.U8 → Std.U64 → Result (core.result.Result Std.U64 E)
  live_close_fee_quote_e6 : Std.U64 → Std.U64 → Std.U16 →
    Result (core.result.Result Std.U64 E)

/-- On every input each helper returns and reads as its specification: `lossGross` of the signed
    delta; `liability` of the solvency, the position, the closeout price bound, the cumulative
    funding index and the optional candidate; `remainingUpper` and `positiveRequired` on whether
    the market has a funded loss; `feeQuote` of the gross credit, the locked minimum pnl and the
    locked fee rate. -/
structure Refines (m : Model) : Prop where
  loss_gross : ∀ d, Interface.Refines m.code (m.owner_delta_loss_and_gross_credit d)
    (fun v => (v.1.val, v.2.val)) (lossGross d.val)
  liability : ∀ s p price index o, Interface.Refines m.code
    (m.live_close_liability s p price index o) m.cand
    (liability (m.solvency s).solv (m.sameSP s p) (m.position p).pos price.val index.val
      (o.map m.cand))
  upper : ∀ s c price index, Interface.Refines m.code
    (m.remaining_positive_upper s c price index) (·.val)
    (remainingUpper (m.solvency s).funded.isSome (m.cand c) price.val index.val)
  required : ∀ s c gross price index pHi d backing, Interface.Refines m.code
    (m.live_positive_atoms_required s c gross price index pHi d backing) (·.val)
    (positiveRequired (m.solvency s).funded.isSome (m.cand c) gross.val price.val index.val
      pHi.val d.val backing.val)
  fee : ∀ gross minPnl bps, Interface.Refines m.code
    (m.live_close_fee_quote_e6 gross minPnl bps) (·.val)
    (feeQuote gross.val minPnl.val bps.val)

end Interface.CloseHelpers
