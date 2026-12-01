/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.U256

/-!
# Interface of the `num::u256` operations not stated in `Interface.U256`

The extracted `num::u256` operations of `U256` at commit d8a4d29f that `Interface.U256` does not
state, and the two `num::q64` products: `checked_add` (u256.rs:35), `checked_sub` (u256.rs:49),
`checked_mul_u64` (u256.rs:69), `checked_mul_u128` (u256.rs:83), `div_rem_bounded`
(u256.rs:100), `div_ceil_bounded` (u256.rs:146), `mul_q64_floor` (q64.rs:4) and `mul_q64_ceil`
(q64.rs:16). Their limb loops over `iter_mut` are read through the hand model of `NOTES.md`
(section 4, item 6), on which each loop runs `for index in 0..4`. For each one, its signature and
what it returns on every input: the exact result, or a refusal with a named error, never a wrapped
value. A `U256` is its four 64-bit limbs, least significant first, worth `Interface.U256.value`;
`MathError` is read as `Interface.Error.MathErr`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.U256Ops
open Interface.U256

/-- The extracted functions, with an abstract `MathError` `E` read through `math`. -/
structure Model where
  E : Type
  math : E → Interface.Error.MathErr
  checked_add : Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (core.result.Result (Array Std.U64 4#usize) E)
  checked_sub : Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (core.result.Result (Array Std.U64 4#usize) E)
  checked_mul_u64 : Array Std.U64 4#usize → Std.U64 →
    Result (core.result.Result (Array Std.U64 4#usize) E)
  checked_mul_u128 : Array Std.U64 4#usize → Std.U128 →
    Result (core.result.Result (Array Std.U64 4#usize) E)
  div_rem_bounded : Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (core.result.Result (Array Std.U64 4#usize × Array Std.U64 4#usize) E)
  div_ceil_bounded : Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (core.result.Result (Array Std.U64 4#usize) E)
  mul_q64_floor : Std.U128 → Std.U128 → Result (core.result.Result Std.U128 E)
  mul_q64_ceil : Std.U128 → Std.U128 → Result (core.result.Result Std.U128 E)

/-- What each function returns, on every input.
    - `checked_add`: the sum of the values below `2^256`, `U256Overflow` from `2^256` on.
    - `checked_sub`: the difference when the first value is at least the second, `U256Underflow`
      otherwise.
    - `checked_mul_u64`, `checked_mul_u128`: the product below `2^256`, `U256Overflow` from
      `2^256` on.
    - `div_rem_bounded`: `ZeroDenominator` for a zero denominator, otherwise the quotient and the
      remainder of the values.
    - `div_ceil_bounded`: `ZeroDenominator` for a zero denominator, otherwise the quotient
      rounded up.
    - `mul_q64_floor`: `ZeroPrice` when either factor is zero, otherwise the product divided by
      `2^64` and rounded down when that is below `2^128`, `InvalidNarrowing` from `2^128` on.
    - `mul_q64_ceil`: the same, the product divided by `2^64` rounded up. -/
structure Refines (m : Model) : Prop where
  checked_add : ∀ a b, ∃ r, m.checked_add a b = ok r ∧
    (value a + value b < 2 ^ 256 → ∃ c, r = .Ok c ∧ value c = value a + value b) ∧
    (2 ^ 256 ≤ value a + value b → ∃ e, r = .Err e ∧ m.math e = .U256Overflow)
  checked_sub : ∀ a b, ∃ r, m.checked_sub a b = ok r ∧
    (value b ≤ value a → ∃ c, r = .Ok c ∧ value c = value a - value b) ∧
    (value a < value b → ∃ e, r = .Err e ∧ m.math e = .U256Underflow)
  checked_mul_u64 : ∀ a v, ∃ r, m.checked_mul_u64 a v = ok r ∧
    (value a * v.val < 2 ^ 256 → ∃ c, r = .Ok c ∧ value c = value a * v.val) ∧
    (2 ^ 256 ≤ value a * v.val → ∃ e, r = .Err e ∧ m.math e = .U256Overflow)
  checked_mul_u128 : ∀ a v, ∃ r, m.checked_mul_u128 a v = ok r ∧
    (value a * v.val < 2 ^ 256 → ∃ c, r = .Ok c ∧ value c = value a * v.val) ∧
    (2 ^ 256 ≤ value a * v.val → ∃ e, r = .Err e ∧ m.math e = .U256Overflow)
  div_rem_bounded : ∀ a d, ∃ r, m.div_rem_bounded a d = ok r ∧
    (value d = 0 → ∃ e, r = .Err e ∧ m.math e = .ZeroDenominator) ∧
    (value d ≠ 0 → ∃ q s, r = .Ok (q, s) ∧ value q = value a / value d ∧
      value s = value a % value d)
  div_ceil_bounded : ∀ a d, ∃ r, m.div_ceil_bounded a d = ok r ∧
    (value d = 0 → ∃ e, r = .Err e ∧ m.math e = .ZeroDenominator) ∧
    (value d ≠ 0 → ∃ c, r = .Ok c ∧ value c = (value a + value d - 1) / value d)
  mul_q64_floor : ∀ x y, ∃ r, m.mul_q64_floor x y = ok r ∧
    (x.val = 0 ∨ y.val = 0 → ∃ e, r = .Err e ∧ m.math e = .ZeroPrice) ∧
    (x.val ≠ 0 → y.val ≠ 0 → x.val * y.val / 2 ^ 64 < 2 ^ 128 →
      ∃ z, r = .Ok z ∧ z.val = x.val * y.val / 2 ^ 64) ∧
    (x.val ≠ 0 → y.val ≠ 0 → 2 ^ 128 ≤ x.val * y.val / 2 ^ 64 →
      ∃ e, r = .Err e ∧ m.math e = .InvalidNarrowing)
  mul_q64_ceil : ∀ x y, ∃ r, m.mul_q64_ceil x y = ok r ∧
    (x.val = 0 ∨ y.val = 0 → ∃ e, r = .Err e ∧ m.math e = .ZeroPrice) ∧
    (x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val + 2 ^ 64 - 1) / 2 ^ 64 < 2 ^ 128 →
      ∃ z, r = .Ok z ∧ z.val = (x.val * y.val + 2 ^ 64 - 1) / 2 ^ 64) ∧
    (x.val ≠ 0 → y.val ≠ 0 → 2 ^ 128 ≤ (x.val * y.val + 2 ^ 64 - 1) / 2 ^ 64 →
      ∃ e, r = .Err e ∧ m.math e = .InvalidNarrowing)

end Interface.U256Ops
