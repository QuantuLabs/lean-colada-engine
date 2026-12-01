/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.SolvencyEncodes

/-!
# Interface of the extracted `solvency_encodes_to`

Interface of the extracted `solvency_encodes_to` (`accounting/solvency.rs:122`, programs/engine
at commit d8a4d29f). The solvency account and the encoder's bytes are abstract. The encoder
`MarketSolvencyVNext::encode` is kept opaque at extraction: the statement assumes that it
returns on the account, and reads its answer.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SolvencyEncodes
open RealSpec.SolvencyEncodes

/-- The extracted function, the encoder and the error codes. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  B : Type
  decB : DecidableEq B
  encode : S → Result (core.result.Result B E)
  solvency_encodes_to : S → B → Result (core.result.Result Bool E)

instance (m : Model) : DecidableEq m.B := m.decB

/-- An answer of the encoder: the bytes it writes, or the code of its error. -/
def Model.encR (m : Model) : core.result.Result m.B m.E → Except Nat m.B
  | .Ok v => .ok v
  | .Err e => .error (m.code e)

/-- The statement: when the encoder returns `y` on the account, the function returns, and its
    answer is `encodesTo` of the encoder's answer and the bytes given. -/
structure Refines (m : Model) : Prop where
  encodes_to : ∀ s b y, m.encode s = ok y →
    Interface.Refines m.code (m.solvency_encodes_to s b) (fun x => x) (encodesTo (m.encR y) b)

end Interface.SolvencyEncodes
