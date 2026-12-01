/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic

/-!
# Interface of the extracted `error` conversions

The extracted `error` conversions at commit 8f7606dd: `From<ColadaError>` (error.rs:189),
`From<MatcherError>` (error.rs:163) and `From<MathError>` (error.rs:216) for `EngineError`.
`ColadaError` and `MatcherError` are abstract, read through the number each variant is declared
with; `MathError` is read as `MathErr`, its nine variants in declaration order.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Error

/-- The variants of `MathError` (error.rs:203), in declaration order. -/
inductive MathErr where
  | InvalidDecimals
  | ZeroPrice
  | InvertedPriceBounds
  | OutOfEnvelope
  | U256Overflow
  | U256Underflow
  | ZeroDenominator
  | InvalidNarrowing
  | InsufficientFreeAtoms
deriving DecidableEq

/-- The code `From<MathError>` gives each `MathError`: the number of the `ColadaError` it becomes,
    `InvalidCollateralProfile = 72`, `InvalidOraclePrice = 29`, `Overflow = 12`, `Underflow = 13`
    or `InsufficientBalance = 22`. -/
def mathCode : MathErr → Nat
  | .InvalidDecimals => 72
  | .ZeroPrice => 29
  | .InvertedPriceBounds => 29
  | .OutOfEnvelope => 12
  | .U256Overflow => 12
  | .U256Underflow => 13
  | .ZeroDenominator => 12
  | .InvalidNarrowing => 12
  | .InsufficientFreeAtoms => 22

/-- The extracted conversions, with an abstract `EngineError` `E` read through `code`, the
    abstract `ColadaError` and `MatcherError` with the number of each variant (`e as u32`), and
    `MathError` read as `MathErr`. -/
structure Model where
  E : Type
  code : E → Nat
  Colada : Type
  coladaNum : Colada → Nat
  Matcher : Type
  matcherNum : Matcher → Nat
  Math : Type
  math : Math → MathErr
  from_colada : Colada → Result E
  from_matcher : Matcher → Result E
  from_math : Math → Result E

/-- What each conversion returns, on every input: the code of a `ColadaError` or a `MatcherError`
    is its number, below `2^32`; the code of a `MathError` is `mathCode`, `MathError` read as
    `MathErr` one to one. None of them panics. -/
structure Refines (m : Model) : Prop where
  from_colada : ∀ e, ∃ r, m.from_colada e = ok r ∧ m.code r = m.coladaNum e
  from_matcher : ∀ e, ∃ r, m.from_matcher e = ok r ∧ m.code r = m.matcherNum e
  from_math : ∀ e, ∃ r, m.from_math e = ok r ∧ m.code r = mathCode (m.math e)
  colada_lt : ∀ e, m.coladaNum e < 2 ^ 32
  matcher_lt : ∀ e, m.matcherNum e < 2 ^ 32
  math_inj : ∀ a b, m.math a = m.math b → a = b
  math_surj : ∀ x, ∃ a, m.math a = x

end Interface.Error
