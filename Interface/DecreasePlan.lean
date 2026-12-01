/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.DecreasePlanM

/-!
# Interface of the extracted `apply_live_decrease_position_plan`

Interface of the extracted `apply_live_decrease_position_plan` (`accounting/close.rs:505`,
programs/engine at commit d8a4d29f). The position and the plan are abstract: a position is read
through the fields the decrease reads (`pos`), the fields it writes (`written`, `allocated`) and
the rest of its fields (`rest`); a plan through the position revision it expects
(`nextRevision`). The position encoder `PositionVNext::encode` is a function of the program
outside the extraction: it is abstract here, and the statement holds whatever it returns.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.DecreasePlan
open RealSpec.DecreaseM RealSpec.DecreasePlanM

/-- The extracted function and the encoder, with an abstract `EngineError` `E` read through
    `code`, an abstract position `P`, the encoder's bytes `B`, the type `R` of the fields the
    decrease does not read or write, an abstract plan `L`, and the error `mismatch` the function
    returns when the candidate's revision is not the plan's. -/
structure Model where
  E : Type
  code : E → Nat
  P : Type
  B : Type
  R : Type
  L : Type
  pos : P → RealSpec.DecreaseM.Pos
  written : P → Next
  allocated : P → Nat
  rest : P → R
  nextRevision : L → Nat
  mismatch : E
  encode : P → Result (core.result.Result B E)
  apply_live_decrease_position_plan : P → Std.U64 → L → Result (core.result.Result P E)

/-- The candidate `c` after its encoding and the check of its revision against the plan `l`: the
    encoder's error when it answers `Err`; otherwise `c` when its revision is the plan's, and
    `mismatch` when it is not. -/
def Model.planThen (m : Model) (l : m.L) (c : m.P) : Result (core.result.Result m.P m.E) := do
  let x ← m.encode c
  match x with
  | .Ok _ => if (m.written c).revision = m.nextRevision l then ok (.Ok c) else ok (.Err m.mismatch)
  | .Err e => ok (.Err e)

/-- What the function returns on `p` and the plan `l` when the specification answers `s`: an
    error of code `c`; or, for the written fields `n` and the remaining allocation `r`, a candidate
    whose written fields are `n`, whose allocation is `r` and whose other fields are those of `p`,
    after its encoding and the revision check. -/
def Model.Answer (m : Model) (p : m.P) (l : m.L) (x : Result (core.result.Result m.P m.E)) :
    Except Nat (Next × Nat) → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok (n, r) => ∃ c, m.written c = n ∧ m.allocated c = r ∧ m.rest c = m.rest p ∧
      x = m.planThen l c

/-- The size read is that of an `i64` and the funding checkpoint that of an `i128`; the fields
    read include the ones written, and the other fields read are among the rest; `mismatch` is
    `StateVersionMismatch`; and the function is `RealSpec.DecreasePlanM.plan` on every position,
    reduction and plan. -/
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
  mismatch_code : m.code m.mismatch = STATE_VERSION_MISMATCH
  plan : ∀ p (reduce : Std.U64) l,
    m.Answer p l (m.apply_live_decrease_position_plan p reduce l)
      (plan (m.allocated p) (m.pos p) reduce.val)

end Interface.DecreasePlan
