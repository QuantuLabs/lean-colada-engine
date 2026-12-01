/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Interface.CloseoutCap
public import Interface.SettlerExpiry
public import Spec.ExpireRewards

/-!
# Interface of the extracted `candidate_expire_settler_rewards`

Interface of the extracted `candidate_expire_settler_rewards` (`accounting/liquidation.rs:444`,
programs/engine at commit d8a4d29f). The market margin account, the solvency account, the
candidate and the encoder's bytes are abstract. A margin is read through the fields the expiry
reads or writes (`rdG`) and through the rest of its fields (`idG`). The margin encoder
`MarketMarginVNext::encode` and the wide conversion `atoms_debit_ceil_wide` are kept opaque at
extraction: the statements assume that the encoder returns on every margin and that the
conversion returns, and read their answers.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ExpireRewards
open RealSpec.ExpireRewards

/-- A `u64` as a `U256`, least significant limb first. -/
def u256Of (v : Std.U64) : Array Std.U64 4#usize := Array.make 4#usize [v, 0#u64, 0#u64, 0#u64]

/-- The extracted function, the margin encoder, the conversion and their readers. `same` is the
    test that the margin and the solvency account name the same market, incarnation, collateral
    descriptor and descriptor hash; `ready` that the market is settled and the solvency account
    terminal, in its collecting phase, with its funding not frozen; `quote` and `pLo` are the
    solvency account's terminal positive quote and the collateral's low price of its last joint
    observation; `next g d` is the margin after the expiry with the backing delta `d`, which the
    function encodes. A `MathError` is read as `Interface.Error.MathErr` (`math`). -/
structure Model where
  E : Type
  code : E → Nat
  Mth : Type
  math : Mth → Interface.Error.MathErr
  G : Type
  S : Type
  C : Type
  B : Type
  IdG : Type
  rdG : G → Margin
  idG : G → IdG
  same : G → S → Bool
  ready : G → S → Bool
  quote : S → Std.U64
  pLo : S → Std.U128
  next : G → Nat → G
  margin : C → G
  surplus : C → Std.U64
  encode : G → Result (core.result.Result B E)
  debit : Array Std.U64 4#usize → Std.U128 → Std.U8 →
    Result (core.result.Result (Array Std.U64 4#usize) Mth)
  candidate_expire_settler_rewards : G → S → Std.U8 → Bool → Result (core.result.Result C E)

/-- The margin encoder's answer on a margin. -/
def Model.encC (m : Model) (g : m.G) : Option Nat :=
  Interface.SettlerExpiry.encAnswer m.code (m.encode g)

/-- A candidate read as its margin and its creator surplus. -/
def Model.rdC (m : Model) (c : m.C) : Margin × Nat := (m.rdG (m.margin c), (m.surplus c).val)

/-- The statements: when the encoder returns on every margin and the conversion returns `r` on
    the terminal positive quote, the low price and the decimals, the function returns, and its
    answer is `expire` on the margin, with the conversion's answer and the encoder's answers on
    the margin and on the margin after; the margin of a candidate keeps every field the expiry
    does not write. -/
structure Refines (m : Model) : Prop where
  expire : ∀ g s d closed r, (∀ x, ∃ y, m.encode x = ok y) →
    m.debit (u256Of (m.quote s)) (m.pLo s) d = ok r →
    Interface.Refines m.code (m.candidate_expire_settler_rewards g s d closed) m.rdC
      (expire (m.rdG g) (m.same g s) (m.ready g s) closed (Interface.CloseoutCap.wide m.math r)
        (m.encC g) (fun k => m.encC (m.next g k)))
  keeps : ∀ g s d closed r c, (∀ x, ∃ y, m.encode x = ok y) →
    m.debit (u256Of (m.quote s)) (m.pLo s) d = ok r →
    m.candidate_expire_settler_rewards g s d closed = ok (.Ok c) → m.idG (m.margin c) = m.idG g

end Interface.ExpireRewards
