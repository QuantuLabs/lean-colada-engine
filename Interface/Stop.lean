/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.Stop

/-!
# The outcome of an extracted function on every input

A total specification answers, for every input, either a value or the way the Rust function
stops (`RealSpec.Stop`). `Outcome f x s` reads the extracted function's result `x` against such
an answer `s`: a value read by `f` as `v` when `s` is `v`, and the translation's failure of the
stop otherwise (`integerOverflow`, `arrayOutOfBounds`, `panic`).

No extracted body: the extracted code and the proofs that it has these outcomes are kept outside
this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface

/-- The translation's failure for each way a Rust function stops. -/
def stopError : RealSpec.Stop → Error
  | .integerOverflow => .integerOverflow
  | .arrayOutOfBounds => .arrayOutOfBounds
  | .panic => .panic

/-- `x` has the outcome `s`: when `s` is a value `v`, `x` returns a value that `f` reads as `v`;
    when `s` is a stop `k`, `x` fails with the translation's failure for `k`. -/
def Outcome {α V : Type} (f : α → V) (x : Result α) : Except RealSpec.Stop V → Prop
  | .ok v => ∃ a, x = ok a ∧ f a = v
  | .error k => x = fail (stopError k)

/-- A Rust `Result` that refines `s` has the outcome `s`, read through `readR`. -/
theorem Outcome.of_refines {T E V : Type} {code : E → Nat} {f : T → V}
    {x : Result (core.result.Result T E)} {s : Except Nat V} (h : Refines code x f s) :
    Outcome (readR code f) x (.ok s) := h

end Interface
