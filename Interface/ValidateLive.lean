/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.ValidateLive

/-!
# Interface of the extracted `validate_live_inactive_unlatched_solvency`

Interface of the extracted `validate_live_inactive_unlatched_solvency`
(`accounting/solvency.rs:23`, programs/engine at commit d8a4d29f). The solvency account and the
encoder's bytes are abstract. An account is read through the fields the check reads (`rdS`) and
its last joint observation (`obs`). The encoder `MarketSolvencyVNext::encode` is kept opaque at
extraction: the statement assumes that it returns on the account, and reads its answer.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ValidateLive
open RealSpec.SolvencyCheck RealSpec.ValidateLive

/-- The extracted function, the encoder and their readers. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  B : Type
  rdS : S → Live
  obs : S → Obs
  encode : S → Result (core.result.Result B E)
  validate_live_inactive_unlatched_solvency : S → Result (core.result.Result B E)

/-- An answer of the encoder: the bytes it writes, or the code of its error. -/
def Model.encR (m : Model) : core.result.Result m.B m.E → Except Nat m.B
  | .Ok v => .ok v
  | .Err e => .error (m.code e)

/-- The statement: when the encoder returns `y` on the account, the function returns, and its
    answer is `validateLive` of the encoder's answer, the account and its observation. -/
structure Refines (m : Model) : Prop where
  validate : ∀ s y, m.encode s = ok y →
    Interface.Refines m.code (m.validate_live_inactive_unlatched_solvency s) (fun x => x)
      (validateLive (m.encR y) (m.rdS s) (m.obs s))

end Interface.ValidateLive
