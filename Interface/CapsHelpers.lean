/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic
public import Spec.CapsHelpers
/-!
# Interface of the long division `div_limbs` of `oracle/caps.rs`

`div_limbs` (`programs/engine/src/oracle/caps.rs:80`, program commit 5b65de6c, engine tree
35112c97) with the signature Aeneas gives it, and `Refines`: on every input it panics with a
division by zero exactly where `divLimbsAt` of `Spec/CapsHelpers.lean` is `none`, and otherwise
returns limbs whose values are `divLimbsAt`'s. This file states the property; it does not prove
it and does not establish what the caller passes.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CapsHelpers
open RealSpec.CapsHelpers

/-- The values of the five limbs of an array, least significant first. -/
def limbs (a : Array Std.U64 5#usize) : List Nat := a.val.map (·.val)

/-- `div_limbs` as Aeneas extracts it: the limbs, the divisor, the starting remainder. -/
structure Model where
  div_limbs : Array Std.U64 5#usize → Std.U128 → Std.U128 → Result (Array Std.U64 5#usize)

/-- On every input, `div_limbs` fails with `divisionByZero` where `divLimbsAt` is `none`, and
    otherwise returns limbs whose values are `divLimbsAt`'s. -/
structure Refines (m : Model) : Prop where
  div_limbs : ∀ wide divisor rem,
    match divLimbsAt (limbs wide) divisor.val rem.val with
    | none => m.div_limbs wide divisor rem = fail .divisionByZero
    | some w => ∃ a, m.div_limbs wide divisor rem = ok a ∧ limbs a = w

end Interface.CapsHelpers
