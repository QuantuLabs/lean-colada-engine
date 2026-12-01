/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.DecreaseM

/-!
# Interface of the extracted `candidate_decrease_position`

Interface of the extracted `candidate_decrease_position` (`accounting/position.rs:346`,
programs/engine at commit d8a4d29f). The position is abstract: it is read through the fields the
decrease reads (`pos`), the fields it writes (`written`, `allocated`) and the rest of its fields
(`rest`). The position encoder `PositionVNext::encode` is a function of the program outside the
extraction: it is abstract here, and the statement holds whatever it returns.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Decrease
open RealSpec.DecreaseM

/-- The extracted function and the encoder, with an abstract `EngineError` `E` read through
    `code`, an abstract position `P`, the encoder's bytes `B` and the type `R` of the fields the
    decrease does not read or write. -/
structure Model where
  E : Type
  code : E → Nat
  P : Type
  B : Type
  R : Type
  pos : P → RealSpec.DecreaseM.Pos
  written : P → Next
  allocated : P → Nat
  rest : P → R
  encode : P → Result (core.result.Result B E)
  candidate_decrease_position : P → Std.U64 → Std.U64 → Result (core.result.Result P E)

/-- The candidate `c` after its encoding: `c` when the encoder answers `Ok`, the encoder's error
    when it answers `Err`. -/
def Model.encThen (m : Model) (c : m.P) : Result (core.result.Result m.P m.E) := do
  let x ← m.encode c
  match x with
  | .Ok _ => ok (.Ok c)
  | .Err e => ok (.Err e)

/-- What the decrease of `p` with the remaining allocation `alloc` returns when the specification
    answers `s`: an error of code `c`; or, for the written fields `n`, a candidate whose written
    fields are `n`, whose allocation is `alloc` and whose other fields are those of `p`, after its
    encoding. -/
def Model.Answer (m : Model) (p : m.P) (alloc : Nat) (x : Result (core.result.Result m.P m.E)) :
    Except Nat Next → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok n => ∃ c, m.written c = n ∧ m.allocated c = alloc ∧ m.rest c = m.rest p ∧ x = m.encThen c

/-- The size read is that of an `i64` and the funding checkpoint that of an `i128`; the fields
    read include the ones written, and the other fields read are among the rest; and the decrease
    is `RealSpec.DecreaseM.decrease` on every position, reduction and remaining allocation. -/
structure Refines (m : Model) : Prop where
  size_bound : ∀ p, (m.pos p).size.natAbs ≤ 2 ^ 63
  checkpoint_bound : ∀ p, (m.pos p).fundingCheckpoint.natAbs ≤ 2 ^ 127
  written : ∀ c, (m.pos c).size = (m.written c).size ∧
    (m.pos c).notional = (m.written c).notional ∧
    (m.pos c).fundingCheckpoint = (m.written c).fundingCheckpoint ∧
    (m.pos c).fundingRemainder = (m.written c).fundingRemainder ∧
    (m.pos c).revision = (m.written c).revision
  rest : ∀ c c', m.rest c = m.rest c' → (m.pos c).isOpen = (m.pos c').isOpen ∧
    (m.pos c).entryPrice = (m.pos c').entryPrice ∧
    (m.pos c).pnlRemainder = (m.pos c').pnlRemainder ∧
    (m.pos c).grossCredit = (m.pos c').grossCredit ∧ (m.pos c).feeBps = (m.pos c').feeBps
  decrease : ∀ p (reduce alloc : Std.U64),
    m.Answer p alloc.val (m.candidate_decrease_position p reduce alloc)
      (decrease (m.pos p) reduce.val)

end Interface.Decrease
