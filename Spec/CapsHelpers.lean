/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
/-!
# The long division `div_limbs` of `oracle/caps.rs` on every input

Hand-written specification of `div_limbs` (`programs/engine/src/oracle/caps.rs:80`, program
commit 5b65de6c, engine tree 35112c97): five 64-bit limbs, least significant first, divided by a
128-bit divisor from the most significant limb down, the remainder carried from limb to limb. On
every input: `none` where the Rust panics (a zero divisor, at the first division), otherwise the
five limbs. Each step shifts the remainder left by 64 bits in 128 bits (`rem << 64`: the bits
from `2^128` on are lost), adds the limb, keeps the low 64 bits of the quotient in the limb
(`as u64`) and carries the remainder of the division. Plain Lean on natural numbers; nothing
here is extracted. This file does not establish what the caller (`sampled_floor_usdc`) passes.
-/
@[expose] public section

namespace RealSpec.CapsHelpers

/-- One step of `div_limbs` (caps.rs:83) at limb `k` on the limbs and the remainder `st`: the
    value `(rem mod 2^64) · 2^64 + limb k`; the limb becomes the low 64 bits of its quotient by
    the divisor, the remainder its remainder. -/
def divStep (divisor : Nat) (st : List Nat × Nat) (k : Nat) : List Nat × Nat :=
  let v := st.2 % 2 ^ 64 * 2 ^ 64 + st.1[k]!
  (st.1.set k (v / divisor % 2 ^ 64), v % divisor)

/-- `div_limbs` (caps.rs:80) on every input, the limbs `wide` (least significant first), the
    divisor and the starting remainder: `none` (a division by zero) for a zero divisor; otherwise
    the limbs after the steps at limbs 4, 3, 2, 1 and 0. -/
def divLimbsAt (wide : List Nat) (divisor rem : Nat) : Option (List Nat) :=
  if divisor = 0 then none else some ([4, 3, 2, 1, 0].foldl (divStep divisor) (wide, rem)).1

/-- A zero divisor panics. -/
theorem divLimbsAt_zero (wide : List Nat) (rem : Nat) : divLimbsAt wide 0 rem = none := rfl

/-- Evaluated instance: the limbs `[0, 0, 0, 0, 7]` (the number `7 · 2^256`) by 2 from a zero
    remainder give `[0, 0, 0, 2^63, 3]` (`7 · 2^255`). -/
theorem divLimbsAt_witness :
    divLimbsAt [0, 0, 0, 0, 7] 2 0 = some [0, 0, 0, 2 ^ 63, 3] := by decide

/-- Negative control: the same division does not leave the limbs unchanged. -/
theorem divLimbsAt_rejects : divLimbsAt [0, 0, 0, 0, 7] 2 0 ≠ some [0, 0, 0, 0, 7] := by decide

end RealSpec.CapsHelpers
