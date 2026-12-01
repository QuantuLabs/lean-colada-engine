/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Props.Accept

/-!
# Interface of the extracted `candidate_accept_joint_observation_secure_vnext`

Interface of the extracted `candidate_accept_joint_observation_secure_vnext`
(`accounting/solvency.rs:130`, programs/engine at commit d8a4d29f). The solvency account, the
observation, the funding candidate, the live liability candidate, the commit kind and the next
secure reference are abstract, read through the fields the function reads (`rd`). The candidate
(`cand`) is the account with the observation, the funding candidate's four fields, the live
liability candidate and the next secure reference written; an account is read through its
solvency revision (`revision`) and all its other fields (`rest`). The encoder
`MarketSolvencyVNext::encode` is a function of the program kept opaque at this extraction: the
statement holds on every input on which the encoder returns for the account and for the
candidate, whatever it returns, and the last encoding of a commit is kept as it is (`encThen`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Accept
open RealSpec.AcceptM

/-- The extracted function, the encoder and their readers, with an abstract `EngineError` `E`
    read through `code`; abstract accounts `S`, observations `J`, funding candidates `F`, live
    liability candidates `L`, commit kinds `K` and next secure references `N`; the encoder's bytes
    `B`; the other fields of an account `R`; and the answers `O`, among them `noWrite` and
    `commit c`. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  J : Type
  F : Type
  L : Type
  K : Type
  N : Type
  B : Type
  dec : DecidableEq B
  R : Type
  O : Type
  rd : S → J → F → L → K → N → In
  cand : S → J → F → L → N → S
  revision : S → Nat
  rest : S → R
  noWrite : O
  commit : S → O
  encode : S → Result (core.result.Result B E)
  candidate_accept_joint_observation_secure_vnext :
    S → J → F → L → K → N → Result (core.result.Result O E)

/-- An answer of the encoder: the bytes it writes, or the code of its error. -/
def Model.encR (m : Model) : core.result.Result m.B m.E → Except Nat m.B
  | .Ok v => .ok v
  | .Err e => .error (m.code e)

/-- The commit of `c` after its encoding: `commit c` when the encoder answers `Ok`, its error
    when it answers `Err`. -/
def Model.encThen (m : Model) (c : m.S) : Result (core.result.Result m.O m.E) := do
  let x ← m.encode c
  match x with
  | .Ok _ => ok (.Ok (m.commit c))
  | .Err e => ok (.Err e)

/-- What the function returns when the specification answers, with `C` the candidate: an error of
    code `c`; no write; or the commit, after its encoding, of an account with the solvency revision
    `r` and the other fields of the candidate. -/
def Model.Answer (m : Model) (C : m.S) (x : Result (core.result.Result m.O m.E)) :
    Except Nat Step → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok .noWrite => x = ok (.Ok m.noWrite)
  | .ok (.commit r) => ∃ c, m.revision c = r ∧ m.rest c = m.rest C ∧ x = m.encThen c

/-- The statements: a commit is not `noWrite`; and on every input on which the encoder returns
    `y1` for the account and `y2` for the candidate, the function answers as `accept`. -/
structure Refines (m : Model) : Prop where
  distinct : ∀ c, m.commit c ≠ m.noWrite
  accept : ∀ s j f l k n y1 y2, m.encode s = ok y1 → m.encode (m.cand s j f l n) = ok y2 →
    m.Answer (m.cand s j f l n) (m.candidate_accept_joint_observation_secure_vnext s j f l k n)
      (@accept m.B m.dec (m.encR y1) (m.encR y2) (m.rd s j f l k n))

end Interface.Accept
