/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.SolvencyClose

/-!
# Interface of two extracted functions of `accounting/solvency.rs` on a full close

Interface of two extracted functions of `accounting/solvency.rs` on a full close, programs/engine
at commit d8a4d29f: `spend_funded_loss` (solvency.rs:530) and
`apply_live_close_full_solvency_plan` (:277). The market solvency account, the position, the
funded loss, the observation, the funding accrual candidate, the live liability candidate and
the close plan are abstract, read through the fields these functions read or write; a solvency
account is also read through the rest of its fields (`idS`). What `spend_funded_loss` returns is
stated against `Spec/SolvencyClose.lean`, an `EngineError` read as its code; what
`apply_live_close_full_solvency_plan` writes is stated field by field.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SolvencyClose
open RealSpec.SolvencyClose

/-- An optional answer read as an `Except`: `none` as the error code `c`. -/
def optE {α : Type} (c : Nat) : Option α → Except Nat α
  | none => .error c
  | some v => .ok v

/-- The extracted functions. A funded loss is read through its remaining allowance and spent
    total; a solvency account through its funded loss, last joint observation, four funding fields
    (`fund`, of the same type as the four fields of a funding accrual candidate, `fundOf`), six
    live liability fields (`liab`, of the same type as a live liability candidate, `liabOf`), its
    revision, and the rest of its fields (`idS`); a position through its allocated atoms and entry
    notional; a close plan through its live liability, next solvency revision and next funded
    loss. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  Pos : Type
  FL : Type
  O : Type
  F : Type
  L : Type
  Pl : Type
  FS : Type
  LS : Type
  IdS : Type
  remaining : FL → Std.U64
  spent : FL → Std.U128
  funded : S → Option FL
  allocated : Pos → Std.U64
  entry : Pos → Std.U64
  obs : S → O
  fund : S → FS
  fundOf : F → FS
  liab : S → LS
  liabOf : L → LS
  revision : S → Std.U64
  idS : S → IdS
  planLive : Pl → L
  planRevision : Pl → Std.U64
  planFunded : Pl → Option FL
  spend_funded_loss : S → Pos → Std.U64 → Std.U64 → Result (core.result.Result (Option FL) E)
  apply_live_close_full_solvency_plan : S → O → F → Pl → Result (core.result.Result S E)

/-- A funded loss read as `(remaining, spent)`. -/
def Model.rdFL (m : Model) (x : m.FL) : Nat × Nat := ((m.remaining x).val, (m.spent x).val)

/-- The readers of a solvency account determine it; `spend_funded_loss` returns and reads as
    `spend` on the market's funded loss (`ExecutionBoundsExceeded`, 36, for `none`);
    `apply_live_close_full_solvency_plan` returns, on every input, the account with the given
    observation, the candidate's funding fields, the plan's live liability, next revision and next
    funded loss, and every other field unchanged. -/
structure Refines (m : Model) : Prop where
  solvency_ext : ∀ a b, m.idS a = m.idS b → m.obs a = m.obs b → m.fund a = m.fund b →
    m.liab a = m.liab b → m.revision a = m.revision b → m.funded a = m.funded b → a = b
  spend : ∀ s p loss gross, Interface.Refines m.code (m.spend_funded_loss s p loss gross)
    (Option.map m.rdFL)
    (optE 36 (spend ((m.funded s).map m.rdFL) (m.allocated p).val (m.entry p).val loss.val
      gross.val))
  apply_close : ∀ s o f p, ∃ s', m.apply_live_close_full_solvency_plan s o f p = ok (.Ok s') ∧
    m.obs s' = o ∧ m.fund s' = m.fundOf f ∧ m.liab s' = m.liabOf (m.planLive p) ∧
    m.revision s' = m.planRevision p ∧ m.funded s' = m.planFunded p ∧ m.idS s' = m.idS s

end Interface.SolvencyClose
