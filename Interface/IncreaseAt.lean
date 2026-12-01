/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.IncreaseExact
public import Spec.IncreaseAt

/-!
# Interface of the extracted `increase_entry_price` and `candidate_increase_position_at`

`increase_entry_price` (`accounting/position.rs:266`) and `candidate_increase_position_at`
(`accounting/position.rs:305`), programs/engine at the release tree 5b65de6c (engine tree
35112c97). They replace `candidate_increase_position` of `Interface/Increase.lean`: the increase
now takes a merged entry price, written as given when it is not 0 and computed by
`increase_entry_price` when it is 0. The position, the encoder `PositionVNext::encode` and the
three `U256` operations are read as in `Interface/Increase.lean`; `Model.atZero` is the model of
`Interface/Increase.lean` whose increase is `candidate_increase_position_at` at a merged entry price
of 0, so that the statements of `Interface/Increase.lean`, and the headline theorems on them, hold
of it (`Headline/IncreaseAt.lean`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.IncreaseAt
open RealSpec.IncreaseM RealSpec.IncreaseAt

/-- The two extracted functions, the encoder and the three `U256` operations, with an abstract
    `EngineError` `E` read through `code`, an abstract `MathError` `ME` read through `math`, an
    abstract position `P`, the encoder's bytes `B` and the type `R` of the fields the increase
    does not read or write. -/
structure Model where
  E : Type
  code : E → Nat
  ME : Type
  math : ME → Interface.Error.MathErr
  P : Type
  B : Type
  R : Type
  pos : P → RealSpec.IncreaseM.Pos
  written : P → Next
  rest : P → R
  encode : P → Result (core.result.Result B E)
  checked_mul_u64 : Array Std.U64 4#usize → Std.U64 →
    Result (core.result.Result (Array Std.U64 4#usize) ME)
  div_rem_bounded : Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (core.result.Result (Array Std.U64 4#usize × Array Std.U64 4#usize) ME)
  div_ceil_bounded : Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (core.result.Result (Array Std.U64 4#usize) ME)
  increase_entry_price : Std.U64 → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Bool →
    Result (core.result.Result Std.U64 E)
  candidate_increase_position_at :
    P → Std.I64 → Std.U64 → Std.I128 → Std.U64 → Std.U64 → Result (core.result.Result P E)

/-- The model of `Interface/Increase.lean` whose increase is `candidate_increase_position_at` at a
    merged entry price of 0. -/
def Model.atZero (m : Model) : Interface.Increase.Model where
  E := m.E
  code := m.code
  ME := m.ME
  math := m.math
  P := m.P
  B := m.B
  R := m.R
  pos := m.pos
  written := m.written
  rest := m.rest
  encode := m.encode
  checked_mul_u64 := m.checked_mul_u64
  div_rem_bounded := m.div_rem_bounded
  div_ceil_bounded := m.div_ceil_bounded
  candidate_increase_position p delta price index added :=
    m.candidate_increase_position_at p delta price index added 0#u64

/-- What the three `U256` operations return, as `Interface.Increase.U256Exact` states it. -/
abbrev U256Exact (m : Model) : Prop := Interface.Increase.U256Exact m.atZero

/-- What `increase_entry_price` returns, `x`, for the specification's answer: an error of code `c`,
    or an entry price of value `v`. -/
def Model.EntryAnswer (m : Model) (x : Result (core.result.Result Std.U64 m.E)) :
    Except Nat Nat → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok v => ∃ w : Std.U64, w.val = v ∧ x = ok (.Ok w)

/-- The fields read include the ones written, and the other fields read are among the rest; and,
    when the three `U256` operations return what `U256Exact` states, `increase_entry_price` is
    `RealSpec.IncreaseAt.entryPrice` on every input, and `candidate_increase_position_at` is
    `RealSpec.IncreaseAt.increaseAt` on every position, signed size, price, funding index, added
    atoms and merged entry price. -/
structure Refines (m : Model) : Prop where
  written : ∀ c, (m.pos c).size = (m.written c).size ∧
    (m.pos c).entryPrice = (m.written c).entryPrice ∧
    (m.pos c).notional = (m.written c).notional ∧
    (m.pos c).fundingCheckpoint = (m.written c).fundingCheckpoint ∧
    (m.pos c).fundingRemainder = (m.written c).fundingRemainder ∧
    (m.pos c).allocated = (m.written c).allocated ∧
    (m.pos c).revision = (m.written c).revision
  rest : ∀ c c', m.rest c = m.rest c' → (m.pos c).isOpen = (m.pos c').isOpen ∧
    (m.pos c).pnlRemainder = (m.pos c').pnlRemainder ∧
    (m.pos c).grossCredit = (m.pos c').grossCredit ∧ (m.pos c).feeBps = (m.pos c').feeBps
  entry : U256Exact m → ∀ (old entry dn next price : Std.U64) (buy : Bool),
    m.EntryAnswer (m.increase_entry_price old entry dn next price buy)
      (entryPrice old.val entry.val dn.val next.val price.val buy)
  increase_at : U256Exact m → ∀ p (delta : Std.I64) (price : Std.U64) (index : Std.I128)
    (added merged : Std.U64),
    m.atZero.Answer p (m.candidate_increase_position_at p delta price index added merged)
      (increaseAt (m.pos p) delta.val price.val index.val added.val merged.val)

/-- The statements of `Refines`, and the answers of the three `U256` operations. -/
structure RefinesExact (m : Model) : Prop where
  base : Refines m
  exact : U256Exact m

end Interface.IncreaseAt
