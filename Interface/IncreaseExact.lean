/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Increase

/-!
# Interface of `candidate_increase_position` with its three `U256` operations

The increase `candidate_increase_position` (`accounting/position.rs:263`, programs/engine at
commit d8a4d29f) with the three `U256` operations it calls (`checked_mul_u64`,
`div_rem_bounded`, `div_ceil_bounded`): the statements of `Interface/Increase.lean` and the
answers of the three operations that `Interface.Increase.U256Exact` states, both proven on one
extraction. The headline theorems of `Headline/Increase.lean` are restated with no hypothesis on
the three operations in `Headline/IncreaseExact.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section

namespace Interface.IncreaseExact
open Interface.Increase

/-- The statements of `Interface.Increase`, and the answers of the three `U256` operations. -/
structure Refines (m : Model) : Prop where
  base : Interface.Increase.Refines m
  exact : U256Exact m

end Interface.IncreaseExact
