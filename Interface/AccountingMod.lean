/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.AccountingMod

/-!
# Interface of the extracted functions of `accounting/mod.rs`

Interface of the extracted functions of `accounting/mod.rs` (programs/engine at commit d8a4d29f):
the maintenance check of a liquidation `validate_maintenance_liquidation_vnext` (mod.rs:191), the
binding check `require_same_binding` (:334), the store of a live liability candidate
`LiveLiabilityCandidate::store` (:57) and the eight error constructors `profile_error`,
`ledger_error`, `sequence_error`, `allocation_error`, `conservation_error`, `overflow_error`,
`underflow_error` and `coverage_refused` (:294–:331). The market margin account, the market
solvency account and the live liability candidate are abstract: a margin is read through the
four fields the binding check reads; a solvency account through its six live liability fields
(`liab`, of the same type as a candidate, `liabOf`) and the rest of its fields (`idS`). What the
functions return is stated against `Spec/AccountingMod.lean`, an `EngineError` read as its code.
The vault ledger check `validate_vault_ledger` (:352) has its own model (`LedgerModel`), a margin
read as the `Margin` of `Spec/OpenAllocation.lean`, and is stated against its `marketFree`.

No extracted body: `Refines` and `LedgerRefines` state what the extracted functions return; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.AccountingMod
open RealSpec.AccountingMod

/-- `x` returns (no panic, no failed arithmetic check) an error whose code is `c`. -/
def Code {E : Type} (code : E → Nat) (x : Result E) (c : Nat) : Prop :=
  ∃ e, x = ok e ∧ code e = c

/-- The extracted functions and their readers. A margin is read through its market, market
    incarnation, collateral descriptor and descriptor hash; a solvency account through its six live
    liability fields (`liab`) and its other fields (`idS`); a live liability candidate through its
    six fields (`liabOf`). -/
structure Model where
  E : Type
  code : E → Nat
  G : Type
  S : Type
  L : Type
  LS : Type
  IdS : Type
  market : G → Array Std.U8 32#usize
  incarnation : G → Std.U64
  descriptor : G → Array Std.U8 32#usize
  hash : G → Array Std.U8 32#usize
  liab : S → LS
  liabOf : L → LS
  idS : S → IdS
  profile_error : Result E
  ledger_error : Result E
  sequence_error : Result E
  allocation_error : Result E
  conservation_error : Result E
  overflow_error : Result E
  underflow_error : Result E
  coverage_refused : Result E
  require_same_binding : G → Array Std.U8 32#usize → Std.U64 → Array Std.U8 32#usize →
    Array Std.U8 32#usize → Result (core.result.Result Unit E)
  store : L → S → Result S
  validate_maintenance_liquidation_vnext : Std.U64 → Std.I128 → Std.U64 → Std.U16 → Std.U128 →
    Std.U8 → Result (core.result.Result (Std.I128 × Std.U64) E)

/-- The statements, on every input: each error constructor returns its error, of the stated code;
    `require_same_binding` returns and reads as `binding` of the test that the margin names the
    given market, incarnation, collateral descriptor and descriptor hash; the readers of a solvency
    account determine it, and `store` returns the account with the candidate's six live liability
    fields and every other field unchanged; `validate_maintenance_liquidation_vnext` returns and
    reads as `maintenance` of its arguments, the equity read as an integer and the requirement as a
    natural number. -/
structure Refines (m : Model) : Prop where
  profile_error : Code m.code m.profile_error PROFILE
  ledger_error : Code m.code m.ledger_error LEDGER
  sequence_error : Code m.code m.sequence_error SEQUENCE
  allocation_error : Code m.code m.allocation_error ALLOCATION
  conservation_error : Code m.code m.conservation_error CONSERVATION
  overflow_error : Code m.code m.overflow_error OVERFLOW
  underflow_error : Code m.code m.underflow_error UNDERFLOW
  coverage_refused : Code m.code m.coverage_refused COVERAGE
  binding : ∀ g mk inc d h,
    Interface.Refines m.code (m.require_same_binding g mk inc d h) (fun _ => ())
      (binding (decide (m.market g = mk ∧ m.incarnation g = inc ∧ m.descriptor g = d ∧
        m.hash g = h)))
  solvency_ext : ∀ a b, m.idS a = m.idS b → m.liab a = m.liab b → a = b
  store : ∀ l s, ∃ s', m.store l s = ok s' ∧ m.liab s' = m.liabOf l ∧ m.idS s' = m.idS s
  maintenance : ∀ atoms delta notional bps pLo d,
    Interface.Refines m.code (m.validate_maintenance_liquidation_vnext atoms
        delta notional bps pLo d)
      (fun r => (r.1.val, r.2.val))
      (maintenance atoms.val delta.val notional.val bps.val pLo.val d.val)

/-- `validate_vault_ledger` and the reading of a margin account as the `Margin` of
    `Spec/OpenAllocation.lean` (its recognized raw atoms and its seed, allocated user, backing and
    payable claim atoms among its fields). -/
structure LedgerModel where
  E : Type
  code : E → Nat
  G : Type
  rdG : G → RealSpec.OpenAllocation.Margin
  validate_vault_ledger : G → Std.U64 → Result (core.result.Result Std.U64 E)

/-- `validate_vault_ledger` returns on every input and reads as `marketFree` of the margin and the
    vault's raw atoms. -/
structure LedgerRefines (m : LedgerModel) : Prop where
  ledger : ∀ g vault, Interface.Refines m.code (m.validate_vault_ledger g vault) (fun v => v.val)
    (RealSpec.OpenAllocation.marketFree (m.rdG g) vault.val)

end Interface.AccountingMod
