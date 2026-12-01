/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Error
public import Aeneas.Std.Array

/-!
# Interface of the `num::u256` functions with no limb loop over `iter_mut`

The extracted `num::u256` functions of `U256` that have no limb loop over `iter_mut`, at commit
8f7606dd: `from_u64` (u256.rs:13), `from_u128` (u256.rs:17), `from_limbs_le` (u256.rs:21),
`compare` (u256.rs:25), `checked_shl_64` (u256.rs:89), `bit` (u256.rs:96) and `try_u64`
(u256.rs:158): their signatures and what each one returns. A `U256` is its four 64-bit limbs,
least significant first; `MathError` is read as `Interface.Error.MathErr`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.U256

/-- The value of a list of 64-bit limbs, least significant first. -/
def limbValue : List Std.U64 → Nat
  | [] => 0
  | x :: xs => x.val + 2 ^ 64 * limbValue xs

/-- The value of a `U256`. -/
def value (a : Array Std.U64 4#usize) : Nat := limbValue a.val

/-- The extracted functions, with an abstract `MathError` `E` read through `math`. -/
structure Model where
  E : Type
  math : E → Interface.Error.MathErr
  from_u64 : Std.U64 → Result (Array Std.U64 4#usize)
  from_u128 : Std.U128 → Result (Array Std.U64 4#usize)
  from_limbs_le : Array Std.U64 4#usize → Result (Array Std.U64 4#usize)
  compare : Array Std.U64 4#usize → Array Std.U64 4#usize → Result Ordering
  checked_shl_64 : Array Std.U64 4#usize → Result (core.result.Result (Array Std.U64 4#usize) E)
  bit : Array Std.U64 4#usize → Std.Usize → Result Bool
  try_u64 : Array Std.U64 4#usize → Result (core.result.Result Std.U64 E)

/-- What each function returns, on every input: the conversions keep the value; `compare` is the
    order of the values; `checked_shl_64` multiplies by `2^64` below `2^192` and refuses with
    `U256Overflow` from `2^192` on; `bit` returns bit `i` of the value below 256 and panics from
    256 on; `try_u64` keeps a value below `2^64` and refuses a larger one with
    `InvalidNarrowing`. -/
structure Refines (m : Model) : Prop where
  from_u64 : ∀ v, ∃ a, m.from_u64 v = ok a ∧ value a = v.val
  from_u128 : ∀ v, ∃ a, m.from_u128 v = ok a ∧ value a = v.val
  from_limbs_le : ∀ a, m.from_limbs_le a = ok a
  compare : ∀ a b, m.compare a b = ok (Ord.compare (value a) (value b))
  checked_shl_64 : ∀ a, ∃ r, m.checked_shl_64 a = ok r ∧
    (value a < 2 ^ 192 → ∃ b, r = .Ok b ∧ value b = value a * 2 ^ 64) ∧
    (2 ^ 192 ≤ value a → ∃ e, r = .Err e ∧ m.math e = .U256Overflow)
  bit : ∀ a i, i.val < 256 → m.bit a i = ok (Nat.testBit (value a) i.val)
  bit_panics : ∀ a i, 256 ≤ i.val → ∃ e, m.bit a i = fail e
  try_u64 : ∀ a, ∃ r, m.try_u64 a = ok r ∧
    (value a < 2 ^ 64 → ∃ v, r = .Ok v ∧ v.val = value a) ∧
    (2 ^ 64 ≤ value a → ∃ e, r = .Err e ∧ m.math e = .InvalidNarrowing)

end Interface.U256
