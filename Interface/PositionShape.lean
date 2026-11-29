/-
  Interface of two extracted functions of `accounting/solvency.rs` at commit d8a4d29f:
  `validate_position_shape` (solvency.rs:355) and `u192_mul_u64_u128` (:335). The position is
  abstract, read through the fields the check reads; a 192-bit number is abstract, read through
  `value`, the number its three limbs make, least significant first; an `EngineError` is read as
  its code. Both functions return on every input.
-/
module
public import Interface.Basic
public import Spec.PositionShape
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.PositionShape
open RealSpec.PositionShape

/-- The extracted functions, with an abstract `EngineError` `E` read through `code`, an abstract
    position `P` read through `pos` and an abstract 192-bit number `W` read through `value`. -/
structure Model where
  E : Type
  code : E → Nat
  P : Type
  W : Type
  pos : P → Pos
  value : W → Nat
  validate_position_shape : P → Result (core.result.Result Unit E)
  u192_mul_u64_u128 : Std.U64 → Std.U128 → Result W

/-- The check is `shape` on every position, and the size it reads is that of an `i64`;
    `u192_mul_u64_u128` returns the product of its two arguments. -/
structure Refines (m : Model) : Prop where
  size_bound : ∀ p, (m.pos p).size.natAbs ≤ 2 ^ 63
  shape : ∀ p, Interface.Refines m.code (m.validate_position_shape p) (fun _ => ())
    (shape (m.pos p))
  mul : ∀ a b, ∃ w, m.u192_mul_u64_u128 a b = ok w ∧ m.value w = a.val * b.val

end Interface.PositionShape
