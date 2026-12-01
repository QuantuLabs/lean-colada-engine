/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.TerminalFinalize

/-!
# Interface of the extracted `terminal_finalize_economic_position`

Interface of the extracted `terminal_finalize_economic_position` (`accounting/terminal.rs:637`,
programs/engine at commit d8a4d29f). The position is abstract, read through the fields the
function reads; an `EngineError` is read as its code. The function first encodes the position
(`PositionVNext::encode`, kept opaque at extraction: no model of it is given); the statements
hold on every position whose encoding returns.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.TerminalFinalize
open RealSpec.TerminalFinalize

/-- The extracted function, with an abstract `EngineError` `E` read through `code`, an abstract
    position `P` read through `pos`, `clearNotional p` the position `p` with its entry notional
    set to 0 and every other field unchanged, and the encoder of a position into the abstract
    bytes `B`. -/
structure Model where
  E : Type
  code : E → Nat
  P : Type
  B : Type
  pos : P → Pos
  clearNotional : P → P
  encode : P → Result (core.result.Result B E)
  terminal_finalize_economic_position : P → Result (core.result.Result P E)

/-- The specification of `terminal_finalize_economic_position` on a position whose encoding
    passes: `finalize`, with `.ok true` read as the position with its entry notional cleared and
    `.ok false` as the position itself. -/
def Model.spec (m : Model) (p : m.P) : Except Nat m.P :=
  match finalize (m.pos p) with
  | .ok true => .ok (m.clearNotional p)
  | .ok false => .ok p
  | .error c => .error c

/-- What the function returns: on a position whose encoding passes, `Model.spec`; on a position
    whose encoding is refused, the same error. `clearNotional` changes the entry notional only. -/
structure Refines (m : Model) : Prop where
  clear : ∀ p, m.pos (m.clearNotional p) = { m.pos p with notional := 0 }
  finalize : ∀ p b, m.encode p = ok (.Ok b) →
    Interface.Refines m.code (m.terminal_finalize_economic_position p) id (m.spec p)
  encode_err : ∀ p e, m.encode p = ok (.Err e) →
    m.terminal_finalize_economic_position p = ok (.Err e)

end Interface.TerminalFinalize
