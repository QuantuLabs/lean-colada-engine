/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ValidateLive
public import Spec.FundingM

/-!
# Hand specification of `candidate_funding_accrual_vnext`

Hand specification of `candidate_funding_accrual_vnext` (accounting/solvency.rs:59) at the
program candidate d8a4d29f: the live check of `Spec/ValidateLive.lean` on the market solvency
account, the tests of the funding state, then the funding rate and the funding index step of
`Spec/FundingM.lean` from the last accrual slot to the target slot. Integers, no extracted code;
the account is read through the fields the function reads. A refusal is the code of its error.

A hand-written model: `Interface.FundingAccrual` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.FundingAccrualM
open RealSpec.SolvencyCheck (INVALID_DATA Obs)
open RealSpec.ValidateLive (Live validateLive)
open ColadaEngineM.Funding (FundingError IndexStep fundingRate indexStep)

/-- `ColadaError::Overflow`, read through `EngineError::Custom`. -/
def OVERFLOW : Nat := 12

/-- The code of a funding error: `Custom(Overflow)` and `InvalidInstructionData`. -/
def fcode : FundingError → Nat
  | .overflow => 12
  | .invalidInput => 2 ^ 32 + 1

/-- The fields of the market solvency account that the accrual reads: those of the live check,
    the last joint observation, and the funding state (cumulative index, last accrual slot,
    pre-division remainder, funding state revision). -/
structure Sol where
  live : Live
  obs : Obs
  index : Int
  last : Nat
  remainder : Int
  revision : Nat

/-- The candidate the accrual returns: the funding state revision, the cumulative index, the last
    accrual slot, the pre-division remainder, and whether the step changed the funding state. -/
structure Cand where
  revision : Nat
  index : Int
  last : Nat
  remainder : Int
  changed : Bool

/-- A pre-division remainder of the range the account keeps, -8999 to 8999. -/
def inRange (r : Int) : Bool := decide (-8999 ≤ r ∧ r ≤ 8999)

/-- `candidate_funding_accrual_vnext` on an account `s`, an oracle premium (Q32) and a target slot,
    with `enc` the answer of the account's encoder: the live check; refused with
    `InvalidAccountData` when the last accrual slot is 0, the remainder is out of its range or the
    target is before the last accrual slot; otherwise the funding step from the index and the
    remainder over the slots from the last accrual slot to the target, at the rate of the premium.
    Refused with `InvalidAccountData` when the step's remainder is out of its range. The revision
    grows by 1 when the step changed the state (refused with `Overflow` at `u64::MAX`), and is kept
    otherwise. -/
def accrual {B : Type} (enc : Except Nat B) (s : Sol) (premium : Int) (target : Nat) :
    Except Nat Cand :=
  match validateLive enc s.live s.obs with
  | .error c => .error c
  | .ok _ =>
    if s.last = 0 ∨ inRange s.remainder = false ∨ target < s.last then .error INVALID_DATA
    else
      match fundingRate premium with
      | .error e => .error (fcode e)
      | .ok rate =>
        match indexStep s.index s.remainder s.last (target - s.last) rate with
        | .error e => .error (fcode e)
        | .ok st =>
          if inRange st.carry = false then .error INVALID_DATA
          else if st.changed then
            if s.revision + 1 < 2 ^ 64 then
              .ok ⟨s.revision + 1, st.index, st.lastSlot, st.carry, true⟩
            else .error OVERFLOW
          else .ok ⟨s.revision, st.index, st.lastSlot, st.carry, false⟩

end RealSpec.FundingAccrualM
