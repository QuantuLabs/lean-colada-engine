/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.U256
public import Interface.Stop

/-!
# `U256::bit` on every index

`Interface.U256.Refines.bit` states `bit` (`num/u256.rs:96` under programs/engine/src, program
commit 5b65de6c) on the indices below 256, and `Interface.U256.Refines.bit_panics` states that it
fails from 256 on without naming the failure. `Stops` names it: `arrayOutOfBounds`, the read of
the limb `i / 64` outside the four limbs. `bit_total` joins the two into one statement for every
index, against `bitTotal`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.U256Total
open Interface.U256

/-- Bit `i` of `v` below 256; `arrayOutOfBounds` from 256 on. -/
def bitTotal (v i : Nat) : Except RealSpec.Stop Bool :=
  if i < 256 then .ok (v.testBit i) else .error .arrayOutOfBounds

/-- Below 256, `bitTotal` is the bit of `Interface.U256.Refines.bit`. -/
theorem bitTotal_of_lt {v i : Nat} (h : i < 256) : bitTotal v i = .ok (v.testBit i) := by
  simp only [bitTotal, h, ↓reduceIte]

/-- Bit 255 of `2^255` is set. -/
theorem bitTotal_255 : bitTotal (2 ^ 255) 255 = .ok true := rfl

/-- Index 256 stops. -/
theorem bitTotal_256 : bitTotal 1 256 = .error .arrayOutOfBounds := rfl

/-- `bit` from index 256 on: `arrayOutOfBounds`. -/
structure Stops (m : Model) : Prop where
  bit : ∀ a i, 256 ≤ i.val → m.bit a i = fail .arrayOutOfBounds

/-- `bit` on every input. -/
theorem bit_total {m : Model} (h : Interface.U256.Refines m) (t : Stops m)
    (a : Array Std.U64 4#usize) (i : Std.Usize) :
    Interface.Outcome id (m.bit a i) (bitTotal (value a) i.val) := by
  by_cases hi : i.val < 256
  · rw [bitTotal_of_lt hi]
    exact ⟨_, h.bit a i hi, rfl⟩
  · rw [show bitTotal (value a) i.val = .error .arrayOutOfBounds by
      simp only [bitTotal, hi, ↓reduceIte]]
    exact t.bit a i (by omega)

end Interface.U256Total
