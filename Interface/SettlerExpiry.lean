/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.SettlerExpiry

/-!
# Interface of the extracted `candidate_reclassify_frozen_settler_rewards`

Interface of the extracted `candidate_reclassify_frozen_settler_rewards`
(`accounting/liquidation.rs:423`, programs/engine at commit d8a4d29f). The market margin account,
the solvency account, the candidate and the encoder's bytes are abstract. A margin is read
through its pending settler reward atoms, settlement reward epoch and market revision (`rdM`) and
through the rest of its fields (`idM`). The margin encoder `MarketMarginVNext::encode` is kept
opaque at extraction: the statements read its answer (`encC`), and assume that it returns.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SettlerExpiry
open RealSpec.SettlerExpiry

/-- The extracted function, the margin encoder and their readers. `same` is the test that the
    margin and the solvency account name the same market, incarnation, collateral descriptor and
    descriptor hash; `ready` that the market is settled and the solvency account terminal, in its
    claims-ready phase, with its funding frozen; `next` is the margin with no pending settler
    reward atoms, the next epoch and the next revision, which the function encodes. -/
structure Model where
  E : Type
  code : E → Nat
  M : Type
  S : Type
  C : Type
  B : Type
  IdM : Type
  pending : M → Std.U64
  epoch : M → Std.U32
  rev : M → Std.U64
  idM : M → IdM
  same : M → S → Bool
  ready : M → S → Bool
  next : M → M
  margin : C → M
  surplus : C → Std.U64
  encode : M → Result (core.result.Result B E)
  candidate_reclassify_frozen_settler_rewards : M → S → Result (core.result.Result C E)

/-- A margin read as the specification's `Margin`. -/
def Model.rdM (m : Model) (g : m.M) : Margin :=
  ⟨(m.pending g).val, (m.epoch g).val, (m.rev g).val⟩

/-- The answer of an encoder call: `none` when it encodes, the code of its error when it refuses
    (and `none` when it does not return, which the statements exclude). -/
def encAnswer {B E : Type} (code : E → Nat) (r : Result (core.result.Result B E)) : Option Nat :=
  match r.match with
  | .ok (.Ok _) => none
  | .ok (.Err e) => some (code e)
  | _ => none

/-- The margin encoder's answer on a margin. -/
def Model.encC (m : Model) (g : m.M) : Option Nat := encAnswer m.code (m.encode g)

/-- A candidate read as its margin and its creator surplus. -/
def Model.rdC (m : Model) (c : m.C) : Margin × Nat := (m.rdM (m.margin c), (m.surplus c).val)

/-- The statements: when the encoder returns on every margin, the function returns, and its answer
    is `reclassify` on the margin, with the encoder's answers on the margin and on `next`; the
    margin of a candidate is `next`, which has the margin's other fields. -/
structure Refines (m : Model) : Prop where
  margin_ext : ∀ a b : m.M, m.idM a = m.idM b → m.rdM a = m.rdM b → a = b
  reclassify : ∀ g s, (∀ x, ∃ r, m.encode x = ok r) →
    Interface.Refines m.code (m.candidate_reclassify_frozen_settler_rewards g s) m.rdC
      (reclassify (m.rdM g) (m.same g s) (m.ready g s) (m.encC g) (m.encC (m.next g)))
  reclassify_next : ∀ g s c, (∀ x, ∃ r, m.encode x = ok r) →
    m.candidate_reclassify_frozen_settler_rewards g s = ok (.Ok c) → m.margin c = m.next g
  next_keeps : ∀ g, m.idM (m.next g) = m.idM g

end Interface.SettlerExpiry
