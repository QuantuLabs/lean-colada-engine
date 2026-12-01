/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.CloseReward

/-!
# Interface of the extracted close rewards of `accounting/liquidation.rs`

Interface of the extracted close rewards of `accounting/liquidation.rs`, programs/engine at
commit d8a4d29f: `candidate_accrue_close_reward_vnext` (liquidation.rs:23),
`candidate_claim_close_reward_vnext` (:51) and `candidate_forfeit_close_reward_vnext` (:118).
The reward, the market margin account and the claim candidate are abstract: a reward is read
through the five fields these functions read or write (`rdR`) and through the rest of its
fields (`idR`), a margin likewise (`rdM`, `idM`). What each function returns is stated against
`Spec/CloseReward.lean`, an `EngineError` read as its code; what a successful call leaves as it
was is stated through `idR` and `idM`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CloseReward
open RealSpec.CloseReward

/-- The `EngineError` code of each error: `Custom` of `ColadaError::StateVersionMismatch` (35),
    `Overflow` (12), `NoFeesToClaim` (4) and `CollateralConservationViolation` (77). -/
def rwCode : RwErr → Nat
  | .version => 35
  | .overflow => 12
  | .noFees => 4
  | .conservation => 77

/-- The extracted functions; the reward `R`, its kind `K`, the market margin account `M` and the
    claim candidate `C`. `rdR` reads a reward's liquidation atoms, settlement atoms, settlement
    epoch, revision and paid nonce, `idR` the rest of its fields (beneficiary, market, ...);
    `rdM` reads a margin's settlement reward epoch, payable claims, recognized raw atoms, pending
    settler reward atoms and revision, `idM` all its fields but the last four; `same` tests that
    a reward and a margin name the same market, incarnation, collateral descriptor and
    descriptor hash. -/
structure Model where
  E : Type
  code : E → Nat
  R : Type
  K : Type
  M : Type
  C : Type
  IdR : Type
  IdM : Type
  rdR : R → Reward
  idR : R → IdR
  isSettle : K → Bool
  rdM : M → Margin
  idM : M → IdM
  same : R → M → Bool
  reward : C → R
  margin : C → M
  payout : C → Std.U64
  vaultAfter : C → Std.U64
  accrue : R → K → Std.U64 → Std.U64 → Std.U32 → Result (core.result.Result R E)
  claim : R → M → Std.U64 → Std.U64 → Std.U64 → Result (core.result.Result C E)
  forfeit : R → M → Std.U64 → Std.U64 → Std.U64 → Result (core.result.Result C E)

/-- A claim candidate read as the specification's `Claim`. -/
def Model.rdC (m : Model) (c : m.C) : Claim :=
  ⟨m.rdR (m.reward c), (m.rdM (m.margin c)).payable, (m.rdM (m.margin c)).recognized,
    (m.rdM (m.margin c)).pending, (m.rdM (m.margin c)).rev, (m.payout c).val,
    (m.vaultAfter c).val⟩

/-- On every input, each function returns and reads as its specification; `rdR` with `idR`
    determine a reward, and `rdM` with `idM` a margin; a successful accrual keeps the fields of
    `idR`; a successful claim or forfeit keeps those of `idR` on the reward and those of `idM` on
    the margin. -/
structure Refines (m : Model) : Prop where
  reward_ext : ∀ a b, m.idR a = m.idR b → m.rdR a = m.rdR b → a = b
  margin_ext : ∀ a b, m.idM a = m.idM b → m.rdM a = m.rdM b → a = b
  accrue : ∀ r k atoms ex ep, Interface.Refines m.code (m.accrue r k atoms ex ep) m.rdR
    ((accrue (m.rdR r) (m.isSettle k) atoms.val ex.val ep.val).mapError rwCode)
  accrue_keeps : ∀ r k atoms ex ep n, m.accrue r k atoms ex ep = ok (.Ok n) → m.idR n = m.idR r
  claim : ∀ r g vault ex en, Interface.Refines m.code (m.claim r g vault ex en) m.rdC
    ((claim (m.rdR r) (m.rdM g) (m.same r g) vault.val ex.val en.val).mapError rwCode)
  claim_keeps : ∀ r g vault ex en c, m.claim r g vault ex en = ok (.Ok c) →
    m.idR (m.reward c) = m.idR r ∧ m.idM (m.margin c) = m.idM g
  forfeit : ∀ r g vault ex en, Interface.Refines m.code (m.forfeit r g vault ex en) m.rdC
    ((forfeit (m.rdR r) (m.rdM g) (m.same r g) vault.val ex.val en.val).mapError rwCode)
  forfeit_keeps : ∀ r g vault ex en c, m.forfeit r g vault ex en = ok (.Ok c) →
    m.idR (m.reward c) = m.idR r ∧ m.idM (m.margin c) = m.idM g

end Interface.CloseReward
