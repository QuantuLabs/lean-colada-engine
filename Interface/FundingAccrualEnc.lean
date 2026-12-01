/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.FundingAccrual

/-!
# Interface of `candidate_funding_accrual_vnext` with its solvency encoder

`candidate_funding_accrual_vnext` (`accounting/solvency.rs:59`, programs/engine at d8a4d29f)
with the solvency encoder `MarketSolvencyVNext::encode` (`state/accounts.rs:541`) it calls
translated with it. The encoder checks the account with `validate_intrinsic`, read through its
answer (`intrinsic`), then its last joint observation with `JointObservationVNext::validate_common`,
read through its answer (`observation`); it accepts an account exactly when both pass, and refuses
the others with `InvalidAccountData` (`2^32 + 2`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.FundingAccrualEnc
open RealSpec.FundingAccrualM
open RealSpec.SolvencyCheck (INVALID_DATA)

/-- The models of `Interface.FundingAccrual`, with the answer of `validate_intrinsic` on the account
    (`intrinsic`) and the answer of `validate_common` on its last joint observation
    (`observation`). -/
structure Model extends Interface.FundingAccrual.Model where
  intrinsic : S → Bool
  observation : S → Bool

/-- An account the encoder accepts: `validate_intrinsic` accepts it and `validate_common` accepts
    its last joint observation. -/
def Model.valid (m : Model) (s : m.S) : Bool := m.intrinsic s && m.observation s

/-- What the function returns on every account, premium and target slot: `accrual` of
    `Spec/FundingAccrualM.lean` with an encoder that returns, on an account the encoder accepts;
    `InvalidAccountData` on the others. -/
def Model.answer (m : Model) (s : m.S) (premium : Int) (target : Nat) : Except Nat Cand :=
  if m.valid s then accrual (.ok () : Except Nat Unit) (m.sol s) premium target
  else .error INVALID_DATA

/-- The statements: those of `Interface.FundingAccrual`; the encoder returns on every account, with
    bytes on an account it accepts and with `InvalidAccountData` on the others. -/
structure Refines (m : Model) : Prop where
  base : Interface.FundingAccrual.Refines m.toModel
  encode_ok : ∀ s, m.valid s = true → ∃ b, m.encode s = ok (.Ok b)
  encode_err : ∀ s, m.valid s = false →
    ∃ e, m.encode s = ok (.Err e) ∧ m.code e = INVALID_DATA

end Interface.FundingAccrualEnc
