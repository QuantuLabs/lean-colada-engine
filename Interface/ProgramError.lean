/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Error
public import Spec.ProgramErrorM

/-!
# Interface of the four conversions to `solana_program_error::ProgramError` of `error.rs`

Interface of the four extracted conversions to `solana_program_error::ProgramError` of `error.rs`
(programs/engine at commit d8a4d29f, feature `solana`), with the three conversions to
`EngineError` of the same extraction (`Interface.Error`): `From<MatcherError>` (error.rs:171),
`From<ColadaError>` (error.rs:197), `From<EngineError>` (error.rs:204) and `From<MathError>`
(error.rs:236) for `ProgramError`, each stated on every input against
`Spec/ProgramErrorM.lean`. `ProgramError` and `EngineError` are abstract, read variant by variant
(`prog`, `eng`), one to one; `ColadaError`, `MatcherError` and `MathError` as in
`Interface.Error`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ProgramError
open Spec.ProgramErrorM
open Interface.Error (MathErr mathCode)

/-- The extracted conversions, with an abstract `EngineError` `E` read as `Eng`, an abstract
    `ProgramError` `P` read as `Prog`, and `ColadaError`, `MatcherError` and `MathError` read as in
    `Interface.Error`. -/
structure Model where
  E : Type
  eng : E → Eng
  P : Type
  prog : P → Prog
  Colada : Type
  coladaNum : Colada → Nat
  Matcher : Type
  matcherNum : Matcher → Nat
  Math : Type
  math : Math → MathErr
  from_colada : Colada → Result E
  from_matcher : Matcher → Result E
  from_math : Math → Result E
  prog_of_matcher : Matcher → Result P
  prog_of_colada : Colada → Result P
  prog_of_engine : E → Result P
  prog_of_math : Math → Result P

/-- The three conversions to `EngineError` as an `Interface.Error.Model`, an `EngineError` read
    through its code. -/
def Model.toError (m : Model) : Interface.Error.Model where
  E := m.E
  code e := (m.eng e).code
  Colada := m.Colada
  coladaNum := m.coladaNum
  Matcher := m.Matcher
  matcherNum := m.matcherNum
  Math := m.Math
  math := m.math
  from_colada := m.from_colada
  from_matcher := m.from_matcher
  from_math := m.from_math

/-- The conversions to `EngineError` refine `Interface.Error`; `EngineError` and `ProgramError` are
    read one to one, a `Custom` code being a `u32`; and each conversion to `ProgramError` returns,
    on every input and without failing, the `ProgramError` of its specification: `Custom` of the
    variant's number for a `MatcherError` or a `ColadaError`, `ofEngine` for an `EngineError`, and
    `Custom` of `mathCode` for a `MathError`. -/
structure Refines (m : Model) : Prop where
  error : Interface.Error.Refines m.toError
  eng_inj : ∀ a b, m.eng a = m.eng b → a = b
  eng_lt : ∀ e c, m.eng e = .custom c → c < 2 ^ 32
  prog_inj : ∀ p q, m.prog p = m.prog q → p = q
  prog_lt : ∀ p c, m.prog p = .custom c → c < 2 ^ 32
  prog_of_matcher : ∀ e, ∃ p, m.prog_of_matcher e = ok p ∧ m.prog p = .custom (m.matcherNum e)
  prog_of_colada : ∀ e, ∃ p, m.prog_of_colada e = ok p ∧ m.prog p = .custom (m.coladaNum e)
  prog_of_engine : ∀ e, ∃ p, m.prog_of_engine e = ok p ∧ m.prog p = ofEngine (m.eng e)
  prog_of_math : ∀ e, ∃ p, m.prog_of_math e = ok p ∧ m.prog p = .custom (mathCode (m.math e))

end Interface.ProgramError
