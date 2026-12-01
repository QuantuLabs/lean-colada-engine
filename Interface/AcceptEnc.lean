/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Accept

/-!
# Interface of `candidate_accept_joint_observation_secure_vnext` with its encoder

`candidate_accept_joint_observation_secure_vnext` (`accounting/solvency.rs:130`, programs/engine
at d8a4d29f) with the solvency encoder `MarketSolvencyVNext::encode` (`state/accounts.rs:541`) it
calls, on the account, on the candidate and on the commit, translated with it. The encoder checks
an account with `validate_intrinsic`, read through its answer (`intrinsic`), then its last joint
observation with `JointObservationVNext::validate_common`, read through its answer
(`observation`); it writes the bytes `img` of an account exactly when both pass, and refuses the
others with `InvalidAccountData` (`2^32 + 2`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.AcceptEnc
open RealSpec.AcceptM
open RealSpec.SolvencyCheck (INVALID_DATA)

/-- The models of `Interface.Accept`, with the answer of `validate_intrinsic` on an account
    (`intrinsic`), the answer of `validate_common` on its last joint observation (`observation`)
    and the bytes the encoder writes for an account it accepts (`img`). -/
structure Model extends Interface.Accept.Model where
  intrinsic : S → Bool
  observation : S → Bool
  img : S → B

/-- An account the encoder accepts: `validate_intrinsic` accepts it and `validate_common` accepts
    its last joint observation. -/
def Model.valid (m : Model) (s : m.S) : Bool := m.intrinsic s && m.observation s

/-- The encoder's answer on an account: its bytes when the encoder accepts it,
    `InvalidAccountData` otherwise. -/
def Model.encA (m : Model) (s : m.S) : Except Nat m.B :=
  if m.valid s then .ok (m.img s) else .error INVALID_DATA

/-- What the specification answers on every input: `accept` of `Spec/AcceptM.lean` on the
    encoder's answers for the account and for the candidate. -/
def Model.spec (m : Model) (s : m.S) (j : m.J) (f : m.F) (l : m.L) (k : m.K) (n : m.N) :
    Except Nat Step :=
  @accept m.B m.dec (m.encA s) (m.encA (m.cand s j f l n)) (m.rd s j f l k n)

/-- What the function returns when the specification answers, with `C` the candidate: an error of
    code `c`; no write; or, for the solvency revision `r`, the commit of an account with the
    solvency revision `r` and the other fields of the candidate, returned when the encoder accepts
    that account and refused with `InvalidAccountData` otherwise. -/
def Model.Final (m : Model) (C : m.S) (x : Result (core.result.Result m.O m.E)) :
    Except Nat Step → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok .noWrite => x = ok (.Ok m.noWrite)
  | .ok (.commit r) => ∃ c, m.revision c = r ∧ m.rest c = m.rest C ∧
      ((m.valid c = true ∧ x = ok (.Ok (m.commit c))) ∨
        (m.valid c = false ∧ ∃ e, x = ok (.Err e) ∧ m.code e = INVALID_DATA))

/-- The statements: those of `Interface.Accept`; the encoder returns on every account, with the
    bytes `img` on an account it accepts and with `InvalidAccountData` on the others. -/
structure Refines (m : Model) : Prop where
  base : Interface.Accept.Refines m.toModel
  encode_ok : ∀ s, m.valid s = true → m.encode s = ok (.Ok (m.img s))
  encode_err : ∀ s, m.valid s = false →
    ∃ e, m.encode s = ok (.Err e) ∧ m.code e = INVALID_DATA

end Interface.AcceptEnc
