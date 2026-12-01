/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.U256
public import Spec.IncreaseM

/-!
# Interface of the extracted `candidate_increase_position`

Interface of the extracted `candidate_increase_position` (`accounting/position.rs:263`,
programs/engine at commit d8a4d29f). The position is abstract: it is read through the fields the
increase reads (`pos`), the fields it writes (`written`) and the rest of its fields (`rest`).
The position encoder `PositionVNext::encode` is a function of the program outside the
extraction: it is abstract here, and the statement holds whatever it returns. The three `U256`
operations the increase calls (`checked_mul_u64`, `div_rem_bounded`, `div_ceil_bounded`) have
limb loops over `iter_mut` that this extraction leaves opaque: the statement holds when they
return what `U256Exact` states, which is word for word what `Interface.U256Ops.Refines` states
for them, proven there on the hand model of the limb loops.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Increase
open RealSpec.IncreaseM
open Interface.U256 (value)

/-- The extracted function, the encoder and the three `U256` operations, with an abstract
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
  candidate_increase_position :
    P → Std.I64 → Std.U64 → Std.I128 → Std.U64 → Result (core.result.Result P E)

/-- What the three `U256` operations return, on every input: the product below `2^256` and
    `U256Overflow` from `2^256` on; `ZeroDenominator` for a zero denominator, otherwise the
    quotient and the remainder, or the quotient rounded up. -/
structure U256Exact (m : Model) : Prop where
  checked_mul_u64 : ∀ a v, ∃ r, m.checked_mul_u64 a v = ok r ∧
    (value a * v.val < 2 ^ 256 → ∃ c, r = .Ok c ∧ value c = value a * v.val) ∧
    (2 ^ 256 ≤ value a * v.val → ∃ e, r = .Err e ∧ m.math e = .U256Overflow)
  div_rem_bounded : ∀ a d, ∃ r, m.div_rem_bounded a d = ok r ∧
    (value d = 0 → ∃ e, r = .Err e ∧ m.math e = .ZeroDenominator) ∧
    (value d ≠ 0 → ∃ q s, r = .Ok (q, s) ∧ value q = value a / value d ∧
      value s = value a % value d)
  div_ceil_bounded : ∀ a d, ∃ r, m.div_ceil_bounded a d = ok r ∧
    (value d = 0 → ∃ e, r = .Err e ∧ m.math e = .ZeroDenominator) ∧
    (value d ≠ 0 → ∃ c, r = .Ok c ∧ value c = (value a + value d - 1) / value d)

/-- The candidate `c` after its encoding: `c` when the encoder answers `Ok`, the encoder's error
    when it answers `Err`. -/
def Model.encThen (m : Model) (c : m.P) : Result (core.result.Result m.P m.E) := do
  let x ← m.encode c
  match x with
  | .Ok _ => ok (.Ok c)
  | .Err e => ok (.Err e)

/-- What the increase of `p` returns when the specification answers `s`: an error of code `c`;
    or, for the written fields `n`, a candidate whose written fields are `n` and whose other
    fields are those of `p`, after its encoding. -/
def Model.Answer (m : Model) (p : m.P) (x : Result (core.result.Result m.P m.E)) :
    Except Nat Next → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok n => ∃ c, m.written c = n ∧ m.rest c = m.rest p ∧ x = m.encThen c

/-- The fields read include the ones written, and the other fields read are among the rest; and,
    when the three `U256` operations return what `U256Exact` states, the increase is
    `RealSpec.IncreaseM.increase` on every position, signed size, price, funding index and added
    atoms. -/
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
  increase : U256Exact m → ∀ p (delta : Std.I64) (price : Std.U64) (index : Std.I128)
    (added : Std.U64),
    m.Answer p (m.candidate_increase_position p delta price index added)
      (increase (m.pos p) delta.val price.val index.val added.val)

end Interface.Increase
