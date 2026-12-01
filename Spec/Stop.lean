/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# How a function of the engine stops

The three ways a function of `programs/engine` (program commit 5b65de6c) stops without returning,
as the total specifications name them: a checked arithmetic operation outside its type (Rust's
overflow checks), an element index at or past the end of a slice or an array, and a range index
outside a slice. Nothing extracted.
-/

@[expose] public section

namespace RealSpec

/-- How a Rust function stops without returning: `integerOverflow` for a checked arithmetic
    operation whose result is outside its type, `arrayOutOfBounds` for an element index at or
    past the end of a slice or an array, `panic` for a range index (`&s[a..b]`) outside the
    slice. -/
inductive Stop where
  | integerOverflow
  | arrayOutOfBounds
  | panic
deriving DecidableEq

end RealSpec
