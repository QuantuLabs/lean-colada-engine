/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.PositionShape

/-!
# Interface of five extracted functions of `accounting/solvency.rs` at commit d8a4d29f

Interface of five extracted functions of `accounting/solvency.rs` at commit d8a4d29f:
`validate_position_shape` (solvency.rs:355), `u192_mul_u64_u128` (:335), `u192_checked_add`
(:295), `u192_checked_sub` (:312) and `position_contribution` (:376). The position is abstract,
read through the fields the check reads; a 192-bit number is abstract, read through `value`,
the number its three limbs make, least significant first; an `EngineError` is read as its code.
The five functions return on every input.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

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
  u192_checked_add : W → W → Result (core.result.Result W E)
  u192_checked_sub : W → W → Result (core.result.Result W E)
  position_contribution : P → Result (core.result.Result (Std.U128 × Std.U64 × W) E)

/-- The check is `shape` on every position, the size it reads is that of an `i64` and the
    funding checkpoint that of an `i128`; `u192_mul_u64_u128` returns the product of its two
    arguments; `u192_checked_add` is `add192`, `u192_checked_sub` is `sub192` and
    `position_contribution` is `contribution`, on every input. -/
structure Refines (m : Model) : Prop where
  size_bound : ∀ p, (m.pos p).size.natAbs ≤ 2 ^ 63
  checkpoint_bound : ∀ p, (m.pos p).fundingCheckpoint.natAbs ≤ 2 ^ 127
  shape : ∀ p, Interface.Refines m.code (m.validate_position_shape p) (fun _ => ())
    (shape (m.pos p))
  mul : ∀ a b, ∃ w, m.u192_mul_u64_u128 a b = ok w ∧ m.value w = a.val * b.val
  add : ∀ a b, Interface.Refines m.code (m.u192_checked_add a b) m.value
    (add192 (m.value a) (m.value b))
  sub : ∀ a b, Interface.Refines m.code (m.u192_checked_sub a b) m.value
    (sub192 (m.value a) (m.value b))
  contribution : ∀ p, Interface.Refines m.code (m.position_contribution p)
    (fun r => (r.1.val, r.2.1.val, m.value r.2.2)) (contribution (m.pos p))

end Interface.PositionShape
