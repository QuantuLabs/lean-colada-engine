/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleCaps

/-!
# Interface of two extracted functions of `oracle::caps`

Interface of two extracted functions of `oracle::caps` (programs/engine/src/oracle/caps.rs,
engine tree d8a4d29f): the conversion of a sampled floor to USDC `sampled_floor_usdc` (:55) and
the common support of the priced legs `overlap` (:89). The extraction is made from a copy of the
engine whose limb loops and leg passes run over index ranges and whose division loop is a
separate function (`NOTES.md`, section 4, item 17).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleCapsSampled

/-- A priced leg `(support, sampled)` of the extraction read with numbers. -/
def leg (l : Option (Std.U32 × Std.U32) × Bool) : Spec.OracleCaps.Support × Bool :=
  (Interface.OracleCaps.supp l.1, l.2)

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  sampled_floor_usdc : Std.U128 → Std.U128 → Std.U8 → Result (core.result.Result Std.U128 E)
  overlap : Slice (Option (Std.U32 × Std.U32) × Bool) →
    Result (core.result.Result (Option (Std.U32 × Std.U32)) E)

/-- On every input `sampled_floor_usdc` returns (never panics, never fails an arithmetic check)
    `Spec.OracleCaps.sampledFloorUsdc` of its three numbers, and `InvalidAccountData` when that
    is none; on every leg list `overlap` returns `Spec.OracleCaps.overlap` of the legs read
    with numbers, and `InvalidAccountData` when that is none. -/
structure Refines (m : Model) : Prop where
  sampled_floor_usdc : ∀ (floor lower : Std.U128) (d : Std.U8),
    Interface.Refines m.code (m.sampled_floor_usdc floor lower d) (·.val)
      (Interface.OracleCaps.orBad (Spec.OracleCaps.sampledFloorUsdc floor.val lower.val d.val))
  overlap : ∀ legs : Slice (Option (Std.U32 × Std.U32) × Bool),
    Interface.Refines m.code (m.overlap legs) Interface.OracleCaps.supp
      (Interface.OracleCaps.orBad (Spec.OracleCaps.overlap (legs.val.map leg)))

end Interface.OracleCapsSampled
