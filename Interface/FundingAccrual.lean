/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.FundingAccrualM

/-!
# Interface of the extracted `candidate_funding_accrual_vnext`

Interface of the extracted `candidate_funding_accrual_vnext` (`accounting/solvency.rs:59`,
programs/engine at commit d8a4d29f). The solvency account, the candidate and the encoder's bytes
are abstract. An account is read through the fields the accrual reads (`sol`), a candidate
through its five fields (`cand`). The encoder `MarketSolvencyVNext::encode`, which the live check
calls before anything else, is kept opaque at extraction: the equality assumes that it returns on
the account and reads its answer; `encodes` states that when the accrual returns, so has the
encoder.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.FundingAccrual
open RealSpec.FundingAccrualM

/-- The extracted function, the encoder and their readers. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  B : Type
  C : Type
  sol : S → Sol
  cand : C → Cand
  encode : S → Result (core.result.Result B E)
  candidate_funding_accrual_vnext : S → Std.I64 → Std.U64 → Result (core.result.Result C E)

/-- An answer of the encoder: the bytes it writes, or the code of its error. -/
def Model.encR (m : Model) : core.result.Result m.B m.E → Except Nat m.B
  | .Ok v => .ok v
  | .Err e => .error (m.code e)

/-- The statements: when the accrual returns, the encoder has returned on the account; and when the
    encoder returns `y`, the accrual returns, and its answer is `accrual` of the encoder's answer,
    the account, the premium and the target slot. -/
structure Refines (m : Model) : Prop where
  encodes : ∀ s premium target r, m.candidate_funding_accrual_vnext s premium target = ok r →
    ∃ y, m.encode s = ok y
  funding_accrual : ∀ s premium target y, m.encode s = ok y →
    Interface.Refines m.code (m.candidate_funding_accrual_vnext s premium target) m.cand
      (RealSpec.FundingAccrualM.accrual (m.encR y) (m.sol s) premium.val target.val)

end Interface.FundingAccrual
